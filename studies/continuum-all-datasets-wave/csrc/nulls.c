#include "continuum_wave.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

/* xoshiro256** with SplitMix64 initial state. No process-global RNG. */
typedef struct { uint64_t s[4]; } rng;

static rng start(uint64_t seed)
{
    rng state;
    for (int i = 0; i < 4; ++i) {
        uint64_t x = (seed += UINT64_C(0x9e3779b97f4a7c15));
        x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
        state.s[i] = x ^ (x >> 31);
    }
    return state;
}

static uint64_t draw(rng *r)
{
    uint64_t *s = r->s, t = s[1] << 17, z = s[1]*5;
    z = ((z << 7) | (z >> 57))*9;
    s[2] ^= s[0];
    s[3] ^= s[1];
    s[1] ^= s[2];
    s[0] ^= s[3];
    s[2] ^= t;
    s[3] = (s[3] << 45) | (s[3] >> 19);
    return z;
}

static void shuffle(int n, int *order, rng *r)
{
    order[0] = 0;
    for (uint32_t i = 1; i < (uint32_t)n; ++i) {
        uint64_t u = (draw(r) >> 32)*(i+1);
        if ((uint32_t)u < i+1) {
            uint32_t cutoff = (0u-(i+1)) % (i+1);
            while ((uint32_t)u < cutoff) u = (draw(r) >> 32)*(i+1);
        }
        uint32_t j = (uint32_t)(u >> 32);
        order[i] = (int)i;
        int tmp = order[j];
        order[j] = (int)i;
        order[i] = tmp;
    }
}

/* Modified Gram-Schmidt QR on independent Gaussian vectors. Positive
   normalizers preserve both determinant signs. Q is stored transposed. */
static int haar(int d, rng *r, double *q)
{
    for (int i = 0; i < d; ++i) {
        double *v = q + i*d;
        for (int j = 0; j < d; j += 2) {
            double a = -2*log(((draw(r)>>11)+1.0)*0x1p-53);
            double t = 6.283185307179586*((draw(r)>>11)*0x1p-53);
            v[j] = sqrt(a)*cos(t);
            if (j+1 < d) v[j+1] = sqrt(a)*sin(t);
        }
        for (int pass = 0; pass < 2; ++pass) {
            for (int k = 0; k < i; ++k) {
                double dot = 0;
                for (int j = 0; j < d; ++j) dot += v[j]*q[k*d+j];
                for (int j = 0; j < d; ++j) v[j] -= dot*q[k*d+j];
            }
        }
        double ss = 0;
        for (int j = 0; j < d; ++j) ss += v[j]*v[j];
        if (!(ss > 0)) return -1;
        double inv = 1/sqrt(ss);
        for (int j = 0; j < d; ++j) v[j] *= inv;
    }
    return 0;
}

int cw_haar(int d, uint64_t seed, double *q)
{
    if (!q || d < 1 || d > 64) return -1;
    rng r = start(seed);
    return haar(d,&r,q);
}

static double anisotropy(int n, int d, const double *x)
{
    double s[64*64] = {0}, tr = 0, ss = 0;
    for (int i = 0; i < n; ++i, x += d) {
        double norm = 1e-16;
        for (int j = 0; j < d; ++j) norm += x[j]*x[j];
        double scale = 1/norm;
        for (int j = 0; j < d; ++j) {
            double a = x[j]*scale;
            for (int k = 0; k <= j; ++k) s[j*d+k] += a*x[k];
        }
    }
    for (int j = 0; j < d; ++j) {
        tr += s[j*d+j];
        ss += s[j*d+j]*s[j*d+j];
        for (int k = 0; k < j; ++k) ss += 2*s[j*d+k]*s[j*d+k];
    }
    return 1-tr*tr/(d*ss);
}

static double coherence(int n, int d, const int *order, const double *x, double energy)
{
    double accum = 0;
    for (int h = 1; h <= 3; ++h) {
        double dot = 0;
        for (int i = h; i < n; ++i) {
            const double *a = x + order[i]*d, *b = x + order[i-h]*d;
            for (int j = 0; j < d; ++j) dot += a[j]*b[j];
        }
        double v = (4-h)*dot / (4*energy);
        accum += v*v;
    }
    return accum;
}

static int dimensions(int n, int d, int draws)
{
    return n >= 4 && n <= 65536 && d >= 1 && d <= 64 &&
           draws > 0 && draws <= 1000000;
}

int cw_nulls(int n, int d, const double *x, int draws, uint64_t seed, double *out)
{
    if (!dimensions(n,d,draws) || !x || !out) return -1;
    size_t size = (size_t)n*d;
    double *buf = malloc(2*size*sizeof(*buf));
    int *order = malloc((size_t)n*sizeof(*order));
    int rc = -1;
    if (!buf || !order) goto done;
    double *quant = buf + size, q[64*64], energy = 0, raw = 0;
    rng r = start(seed);
    for (int i = 0; i < n*d; ++i) {
        if (!isfinite(x[i])) goto done;
        quant[i] = nearbyint(4*fmax(-4,fmin(4,x[i])));
        energy += quant[i]*quant[i];
        raw += x[i]*x[i];
    }
    if (!energy || !isfinite(raw)) goto done;
    for (int i = 0; i < n; ++i) order[i] = i;
    for (int b = 0; b <= draws; ++b) {
        double *p = out + 4*b;
        if (b) {
            for (int j = 0; j < d; ++j) {
                shuffle(n,order,&r);
                double sign = (draw(&r)>>63) ? 1 : -1;
                for (int i = 0; i < n; ++i) buf[i*d+j] = sign*x[order[i]*d+j];
            }
            shuffle(n,order,&r);
        }
        p[0] = anisotropy(n,d,b ? buf : x);
        p[1] = coherence(n,d,order,quant,energy);
        double l1 = 0;
        if (b) {
            if (haar(d,&r,q)) goto done;
            for (int i = 0; i < n; ++i) {
                double *row = buf+i*d;
                memset(row,0,(size_t)d*sizeof(*row));
                for (int j = 0; j < d; ++j) {
                    double a = x[i*d+j];
                    for (int k = 0; k < d; ++k) row[k] += a*q[j*d+k];
                }
            }
        }
        for (int i = 0; i < n*d; ++i) l1 += fabs(b ? buf[i] : x[i]);
        p[2] = -l1/sqrt(raw*size);
        p[3] = b ? fabs(anisotropy(n,d,buf)-out[0]) : 0;
    }
    rc = 0;
done:
    free(buf);
    free(order);
    return rc;
}

static void regime(int n, int d, const double *x, const int *order, double *s)
{
    for (int i = 0; i < d*d; ++i) s[i] = 0;
    for (int k = 0; k < n; ++k) {
        const double *row = x+order[k]*d;
        for (int i = 0; i < d; ++i)
            for (int j = 0; j <= i; ++j) s[i*d+j] += row[i]*row[j];
    }
    for (int i = 0; i < d; ++i) {
        s[i*d+i] = s[i*d+i]/n + .01;
        for (int j = 0; j < i; ++j) s[j*d+i] = (s[i*d+j] /= n);
    }
}

struct threshold {
    double value;
    int index;
};

static int compare_threshold(const void *left, const void *right)
{
    const struct threshold *a = left, *b = right;
    return (a->value > b->value) - (a->value < b->value);
}

/* A permutation changes which row occupies each rank, leaving the sorted
   values and gaps fixed. Encode ties by their first rank in each column. */
static void prepare_thresholds(int h, int d, const double *x, int *rank, double *gap)
{
    struct threshold column[512];
    for (int k = 0; k < d; ++k) {
        for (int i = 0; i < h; ++i)
            column[i] = (struct threshold){x[i*d+k], i};
        qsort(column, (size_t)h, sizeof(*column), compare_threshold);
        int first = 0;
        gap[k*h] = column[0].value;
        for (int i = 0; i < h; ++i) {
            if (i) {
                gap[k*h+i] = column[i].value - column[i-1].value;
                if (column[i].value != column[i-1].value) first = i;
            }
            rank[k*h+column[i].index] = first;
        }
    }
}

static int transpose_kernel(int h, const double *g, double *out)
{
    for (int i = 0; i < h; ++i) {
        double mass = 0;
        for (int j = 0; j < h; ++j) {
            double p = g[i*h+j];
            if (!(p >= 0)) return -1;
            mass += p;
            out[j*h+i] = p;
        }
        if (fabs(mass - 1) > 1e-11) return -1;
    }
    return 0;
}

/* Integrate both potentials in one descending sweep. Contiguous columns
   of the two kernels make the inner loop independent across target rows. */
static void panel_loss(int h, int d, const double *panel, const int *order,
                       const int *rank, const double *gap, const double *gt,
                       double *loss, double *out)
{
    int count[512], source[512];
    double t1[512], t2[512], hc[512], sharp[512];
    for (int k = 0; k < d; ++k) {
        memset(count, 0, (size_t)h*sizeof(*count));
        for (int i = 0; i < h; ++i) {
            int r = rank[k*h+order[i]];
            source[r+count[r]++] = i;
            hc[i] = sharp[i] = gap[k*h];
            t1[i] = t2[i] = 0;
        }
        for (int j = h-1; j > 0; --j) {
            const double *a = gt + h*source[j], *b = a + h*h;
            double width = gap[k*h+j];
            for (int i = 0; i < h; ++i) {
                double u = (t1[i] += a[i]);
                double v = (t2[i] += b[i]);
                hc[i] += width*u*u*(3-2*u);
                /* Reflect the upper half to the lower quadratic without
                   branching or changing its evaluation order. */
                double sign = copysign(1, .5-v), base = .5*(1-sign);
                double tail = base + sign*v;
                sharp[i] += width*(base + sign*2*tail*tail);
            }
        }
        for (int i = 0; i < h; ++i) {
            double x = panel[order[i]*d+k];
            loss[i*d+k] = fabs(x-hc[i]);
            loss[h*d+i*d+k] = fabs(x-sharp[i]);
        }
    }
    /* Match the row-major accumulation order of cw_smooth. */
    out[0] = out[1] = 0;
    for (int i = 0; i < h*d; ++i) {
        out[0] += loss[i];
        out[1] += loss[h*d+i];
    }
}

int cw_aux(int n, int d, const double *x, int h, const double *panel,
           const double *g1, const double *g2, int m, const int64_t *y,
           int draws, uint64_t seed, double *out)
{
    if (!dimensions(n,d,draws) || d < 2 || h < 2 || h > n || h > 512 ||
        m < 2 || m > n || m > 256 || !x || !panel || !g1 || !g2 || !y || !out)
        return -1;
    int rc = -1;
    for (int i = 0; i < n*d; ++i) if (!isfinite(x[i])) return -1;
    int *order = malloc((size_t)(n+h*d)*sizeof(*order));
    double *buf = malloc((size_t)(3*h*d+2*h*h)*sizeof(*buf));
    int64_t *shuffled = malloc((size_t)m*d*sizeof(*shuffled));
    if (!order || !buf || !shuffled) goto done;
    int *rank = order+n;
    double *gap = buf+2*h*d, *gt = gap+h*d;
    if (transpose_kernel(h,g1,gt) || transpose_kernel(h,g2,gt+h*h)) goto done;
    double a[64*64], c[64*64], energy = 0, l1 = 0;
    rng r = start(seed);
    for (int i = 0; i < n; ++i) order[i] = i;
    for (int i = 0; i < m*d; ++i) {
        if (y[i] < -(1<<26) || y[i] > (1<<26)) goto done;
        energy += (double)y[i]*y[i];
    }
    for (int i = 0; i < h*d; ++i) l1 += fabs(panel[i]);
    if (!(energy > 0 && l1 > 0 && isfinite(l1))) goto done;
    prepare_thresholds(h,d,panel,rank,gap);
    for (int b = 0; b <= draws; ++b) {
        double *p = out+4*b;
        if (b) shuffle(n,order,&r);
        regime(n/3,d,x,order,a);
        regime(n/3,d,x,order+n/3,c);
        if (cw_distance(d,a,c,p)) goto done;
        if (b) shuffle(h,order,&r);
        panel_loss(h,d,panel,order,rank,gap,gt,buf,p+1);
        p[1] /= l1;
        p[2] /= l1;
        if (!isfinite(p[1]) || !isfinite(p[2])) goto done;
        for (int j = 0; j < d; ++j) {
            if (b) shuffle(m,order,&r);
            int sign = b && (draw(&r)>>63) ? -1 : 1;
            for (int i = 0; i < m; ++i) shuffled[i*d+j] = sign*y[order[i]*d+j];
        }
        uint64_t stats[4];
        if (cw_fit_modular(m,d,2,8,3,2,shuffled,stats)) goto done;
        p[3] = stats[1]/energy;
    }
    rc = 0;
done:
    free(order);
    free(buf);
    free(shuffled);
    return rc;
}
