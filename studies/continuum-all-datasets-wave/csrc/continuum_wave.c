#include "continuum_wave.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

struct sample {
    double value;
    int index;
};

static int compare(const void *left, const void *right)
{
    const struct sample *a = left, *b = right;
    if (a->value == b->value) return a->index - b->index;
    return a->value > b->value ? 1 : -1;
}

int cw_smooth(int n, int d, const double *x, const double *g,
              double *hc, double *sharp, double *linear)
{
    if (!x || !g || !hc || !sharp || !linear || n < 1 || n > 8192 ||
        d < 1 || d > 64) return -1;
    for (int i = 0; i < n; ++i) {
        double mass = 0;
        for (int j = 0; j < n; ++j) {
            double p = g[i*n+j];
            if (!(p >= 0)) return -1;
            mass += p;
        }
        if (fabs(mass - 1) > 1e-11) return -1;
    }
    struct sample *order = malloc((size_t)n * sizeof(*order));
    if (!order) return -2;
    for (int k = 0; k < d; ++k) {
        for (int j = 0; j < n; ++j) {
            double value = x[j*d+k];
            if (!isfinite(value)) {
                free(order);
                return -1;
            }
            order[j] = (struct sample){value, j};
        }
        qsort(order, (size_t)n, sizeof(*order), compare);
        for (int i = 0; i < n; ++i) {
            double h = 0, a = order[0].value, b = a, c = a;
            for (int j = n-1; j > 0; --j) {
                h += g[i*n+order[j].index];
                double gap = order[j].value - order[j-1].value;
                a += gap * h*h * (3 - 2*h);
                b += gap * (h <= 0.5 ? 2*h*h : 1 - 2*(1-h)*(1-h));
                c += gap * h;
            }
            if (!isfinite(a) || !isfinite(b) || !isfinite(c)) {
                free(order);
                return -1;
            }
            hc[i*d+k] = a;
            sharp[i*d+k] = b;
            linear[i*d+k] = c;
        }
    }
    free(order);
    return 0;
}

/* The input caps imply |UV| * step <= 64 * 2^(f+q+1).
   Individual squares fit int64_t, accumulated energy needs an overflow check. */
static int valid(int n, int d, int r, int f, int b, int q, const int64_t *y)
{
    if (n < 1 || n > 256 || d < 1 || d > 64 || r < 0 || r > n || r > d ||
        b < 0 || b > f || f > 12 || q < 1 || q > 10 || !y) return 0;
    for (int i = 0; i < n*d; ++i)
        if (y[i] < -(1<<26) || y[i] > (1<<26)) return 0;
    return 1;
}

static int width(int64_t x)
{
    int w = 0;
    for (; x; x /= 2) ++w;
    return w;
}

static int64_t nearest(int64_t x, int64_t step)
{
    return x < 0 ? -((-x + step/2) / step) : (x + step/2) / step;
}

int cw_wrap(int n, int d, int r, int f, int b, int q, const int64_t *y,
            const int64_t *u, const int64_t *v, int64_t *z, int64_t *g,
            int64_t *e, uint64_t *stats)
{
    if (!valid(n,d,r,f,b,q,y) || (r && (!u || !v)) || !z || !g || !e || !stats)
        return -1;
    int bound = (1 << ((q+b+1)/2))-1;
    for (int i = 0; i < n*r; ++i)
        if (u[i] < -bound || u[i] > bound) return -1;
    for (int j = 0; j < r*d; ++j)
        if (v[j] < -bound || v[j] > bound) return -1;
    int step = 1 << (f-b), period = 1 << (f+q);
    int k = 0, w = 0;
    uint64_t plain = 0, wrap = 0;
    for (int i = 0; i < n*d; ++i) {
        int64_t dot = 0;
        for (int j = 0; j < r; ++j) dot += u[i/d*r+j]*v[j*d+i%d];
        z[i] = dot*step;
        int64_t raw = y[i]-z[i], code = nearest(raw, period);
        g[i] = code*period;
        e[i] = raw-g[i];
        if (code) {
            ++k;
            int bits = 1 + width(llabs(code));
            if (bits > w) w = bits;
        }
        uint64_t term = (uint64_t)(raw*raw);
        if (UINT64_MAX-plain < term) return -2;
        plain += term;
        wrap += (uint64_t)(e[i]*e[i]);
    }
    stats[0] = plain;
    stats[1] = wrap;
    stats[2] = (uint64_t)k;
    stats[3] = k ? 23 + (uint64_t)k*(width(n*d-1)+w) : 0;
    return 0;
}

/* Five alternating bounded integer least-squares updates per outer product. */
static void update(int n, int d, const int64_t *x, int sx, int sy,
                   const int64_t *v, int64_t *u, int step, int bound)
{
    int64_t den = 0;
    for (int j = 0; j < d; ++j) den += v[j]*v[j]*step;
    for (int i = 0; i < n; ++i) {
        int64_t num = 0;
        for (int j = 0; j < d; ++j) num += x[i*sx+j*sy]*v[j];
        int64_t a = den ? nearest(num,den) : 0;
        u[i] = a < -bound ? -bound : a > bound ? bound : a;
    }
}

static int fit(int n, int d, int r, int f, int b, int q, const int64_t *y,
               uint64_t *stats, int modular_only)
{
    if (!valid(n,d,r,f,b,q,y) || !stats) return -1;
    int step = 1 << (f-b), period = 1 << (f+q), bound = (1 << ((q+b+1)/2))-1;
    int64_t *buf = malloc(sizeof(*buf)*(size_t)(3*n*d+n*r+r*d));
    if (!buf) return -2;
    int64_t *x = buf, *g = x+n*d, *e = g+n*d, *u = e+n*d, *v = u+n*r;
    uint64_t plain = 0;
    for (int mod = modular_only; mod <= 1; ++mod) {
        memcpy(x, y, sizeof(*x)*(size_t)(n*d));
        for (int a = 0; a < r; ++a) {
            int pivot = 0;
            int64_t peak = 0, col[256], *row = v+a*d;
            for (int i = 0; i < n*d; ++i) {
                if (mod) x[i] -= nearest(x[i], period)*period;
                if (llabs(x[i]) > peak) {
                    peak = llabs(x[i]);
                    pivot = i/d;
                }
            }
            int scale = (int)sqrt((double)(peak/step));
            scale = scale < 1 ? 1 : scale > bound ? bound : scale;
            for (int j = 0; j < d; ++j)
                row[j] = peak ? nearest(x[pivot*d+j]*scale, peak) : 0;
            for (int k = 0; k < 5; ++k) {
                update(n,d,x,d,1,row,col,step,bound);
                update(d,n,x,1,d,col,row,step,bound);
            }
            for (int i = 0; i < n; ++i) {
                u[i*r+a] = col[i];
                for (int j = 0; j < d; ++j) x[i*d+j] -= step*col[i]*row[j];
            }
        }
        int rc = cw_wrap(n,d,r,f,b,q,y,u,v,x,g,e,stats);
        if (rc) {
            free(buf);
            return rc;
        }
        if (!mod) plain = stats[0];
    }
    if (!modular_only) stats[0] = plain;
    free(buf);
    return 0;
}

int cw_fit(int n, int d, int r, int f, int b, int q, const int64_t *y,
           uint64_t *stats)
{
    return fit(n,d,r,f,b,q,y,stats,0);
}

int cw_fit_modular(int n, int d, int r, int f, int b, int q, const int64_t *y,
                   uint64_t *stats)
{
    return fit(n,d,r,f,b,q,y,stats,1);
}

double cw_rank_bound(int r, int b, int q, double mse)
{
    if (r < 0 || b < 0 || q < 1 || !(mse >= 0 && mse < 1)) return NAN;
    double gap = q - log2(1 + sqrt(mse/(1-mse)));
    return fmax(0, (1-mse)*r*gap/((double)q+b));
}
