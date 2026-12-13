#include "geometry.h"

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

enum { DIM = 64, AREA = DIM * DIM };

static int finite_array(const double *x, int count)
{
    for (int i = 0; i < count; i++)
        if (!isfinite(x[i])) return 0;
    return 1;
}

static int symmetric(int d, const double *a)
{
    if (!a || d < 1 || d > DIM || !finite_array(a, d*d)) return 0;
    for (int i = 1; i < d; i++)
        for (int j = 0; j < i; j++)
            if (fabs(a[i*d+j] - a[j*d+i]) > 1e-12 * (1 + fabs(a[i*d+j]))) return 0;
    return 1;
}

static void product(int d, const double *a, const double *b, double *out)
{
    memset(out, 0, (size_t)d*(size_t)d*sizeof(*out));
    for (int i = 0; i < d; i++)
        for (int k = 0; k < d; k++)
            for (int j = 0; j < d; j++)
                out[i*d+j] += a[i*d+k] * b[k*d+j];
}

/* A = L L^T. Keep just the lower triangular part of L. */
static int factor(int d, const double *a, double shift, double *l)
{
    for (int i = 0; i < d; i++) {
        for (int j = 0; j <= i; j++) {
            double v = a[i*d+j] + (i == j ? shift : 0);
            for (int k = 0; k < j; k++) v -= l[i*d+k] * l[j*d+k];
            if (i == j && !(v > 0)) return -1;
            l[i*d+j] = i == j ? sqrt(v) : v / l[j*d+j];
        }
        for (int j = i+1; j < d; j++) l[i*d+j] = 0;
    }
    return 0;
}

/* Solve L U = I one row at a time. */
static void triangular_solve(int d, const double *l, double *u)
{
    for (int i = 0; i < d; i++) {
        for (int j = 0; j < d; j++) u[i*d+j] = (i == j);
        for (int k = 0; k < i; k++)
            for (int j = 0; j <= k; j++)
                u[i*d+j] -= l[i*d+k] * u[k*d+j];
        for (int j = 0; j <= i; j++) u[i*d+j] /= l[i*d+i];
    }
}

/* Householder reduction to symmetric tridiagonal form. Q is optional:
   distance-only calls do not accumulate a basis. */
static void tridiagonal(int d, double *a, double *ev, double *off, double *q)
{
    if (q) {
        memset(q, 0, (size_t)d*(size_t)d*sizeof(*q));
        for (int i = 0; i < d; i++) q[i*d+i] = 1;
    }
    for (int start = 1; start < d; start++) {
        double *v = a + (start-1)*d;
        off[start-1] = v[start];
        if (start == d-1) break;
        double norm = 0;
        for (int i = start; i < d; i++) norm = hypot(norm, v[i]);
        if (norm == 0) continue;
        norm = copysign(norm, v[start]);
        off[start-1] = -norm;
        for (int i = start; i < d; i++) v[i] /= norm;
        v[start] += 1;
        /* H = I - beta v v^T, H A H = A - v w^T - w v^T. */
        double beta = 1/v[start], projection = 0, w[DIM];
        for (int i = start; i < d; i++) {
            double sum = 0;
            for (int j = start; j < d; j++) sum += a[i*d+j]*v[j];
            w[i] = beta*sum;
            projection += w[i]*v[i];
        }
        for (int i = start; i < d; i++) w[i] -= (0.5*beta*projection)*v[i];
        for (int i = start; i < d; i++)
            for (int j = start; j < d; j++) a[i*d+j] -= v[i]*w[j] + w[i]*v[j];
        if (q)
            for (int i = 0; i < d; i++) {
                double sum = 0;
                for (int j = start; j < d; j++) sum += q[i*d+j]*v[j];
                for (int j = start; j < d; j++) q[i*d+j] -= beta*sum*v[j];
            }
    }
    for (int i = 0; i < d; i++) ev[i] = a[i*d+i];
    off[d-1] = 0;
}

/* Implicit QL with a Wilkinson shift. Used only for the tower and CAT
   metrics. A split isolates a diagonal entry or shrinks the active block. */
static int principal_axes(int d, const double *input, double *ev, double *q)
{
    double a[AREA], off[DIM];
    memcpy(a, input, (size_t)d*(size_t)d*sizeof(*a));
    tridiagonal(d, a, ev, off, q);
    double scale = 0;
    for (int i = 0; i < d; i++) scale = fmax(scale, fabs(ev[i]));
    for (int first = 0; first < d-1; first++) {
        for (int step = 0; ; step++) {
            int last = first;
            while (last < d-1 && fabs(off[last]) >
                   DBL_EPSILON*scale) last++;
            if (first == last) break;
            if (step == 64) return -1;
            double h = 0.5*(ev[first+1] - ev[first]);
            double t = off[first] / (h + copysign(hypot(h, off[first]), h));
            double g = ev[last] - ev[first] + off[first]*t;
            double s = 1, c = 1, carry = 0;
            for (int i = last-1; i >= first; i--) {
                double f = s*off[i], b = c*off[i], r = hypot(g, f);
                off[i+1] = r;
                s = r ? f/r : 0;
                c = r ? g/r : 1;
                double old = ev[i+1] - carry;
                double diff = (ev[i] - old)*s + 2*c*b;
                carry = s*diff;
                ev[i+1] = old + carry;
                g = c*diff - b;
                if (q)
                    for (int j = 0; j < d; j++) {
                        double *pair = q + j*d+i;
                        double x = pair[0], y = pair[1];
                        pair[0] = c*x - s*y;
                        pair[1] = s*x + c*y;
                    }
            }
            ev[first] -= carry;
            off[first] = g;
            off[last] = 0;
        }
    }
    return finite_array(ev, d) ? 0 : -1;
}

int cw_tower(int d, const double *s, double *e, double *q, double *b)
{
    double ev[DIM];
    if (!symmetric(d, s) || !e || !q || !b || principal_axes(d, s, ev, q)) return -1;
    double scale = 0;
    for (int i = 0; i < d; i++) scale = fmax(scale, fabs(ev[i]));
    for (int i = 0; i < d; i++) {
        if (ev[i] < -64*d*DBL_EPSILON*scale) return -1;
        if (ev[i] < 0) ev[i] = 0;
    }

    /* In the common eigenbasis b[m,i] = e_m - ev[i] b[m-1,i].
       Evaluate this difference by omitting factor i in the generating
       polynomial. This avoids catastrophic subtraction in the tail of a
       skew spectrum, and the entire tower still costs O(d^3). */
    memset(b, 0, (size_t)d*(size_t)d*sizeof(*b));
    for (int i = 0; i < d; i++) {
        b[i] = 1;
        int order = 0;
        for (int j = 0; j < d; j++) {
            if (j == i) continue;
            for (int m = ++order; m > 0; m--)
                b[m*d+i] += ev[j] * b[(m-1)*d+i];
        }
    }
    /* Faddeev-LeVerrier trace recurrence m e_m = tr(S B_{m-1}). */
    e[0] = 1;
    for (int m = 1; m <= d; m++) {
        double tr = 0;
        for (int i = 0; i < d; i++) tr += ev[i] * b[(m-1)*d+i];
        e[m] = tr / m;
    }
    return finite_array(e, d+1) && finite_array(b, d*d) ? 0 : -1;
}

static void lift(int d, const double *row, double eps, double *u)
{
    double norm = eps;
    for (int j = 0; j < d; j++) norm = hypot(norm, row[j]);
    for (int j = 0; j < d; j++) u[j] = row[j] / norm;
}

int cw_caelis(size_t n, int d, const double *x, double eps, double lambda,
              double *s, double *e, double *stats)
{
    if (!x || !s || !e || !stats || !n || d < 1 || d > DIM ||
        n > SIZE_MAX / sizeof(double) / d || !isfinite(eps) || eps <= 0 ||
        !isfinite(lambda) || lambda < 0) return -1;
    double mean[DIM] = {0}, cov[AREA] = {0}, u[DIM];
    double compensation[AREA] = {0};
    memset(s, 0, (size_t)d*(size_t)d*sizeof(*s));
    for (size_t k = 0; k < n; k++) {
        const double *row = x + k*d;
        if (!finite_array(row, d)) return -1;
        lift(d, row, eps, u);
        double delta[DIM];
        for (int i = 0; i < d; i++) {
            delta[i] = row[i] - mean[i];
            mean[i] += delta[i] / (k+1);
        }
        for (int i = 0; i < d; i++)
            for (int j = 0; j <= i; j++) {
                cov[i*d+j] += delta[i] * (row[j] - mean[j]);
                double term = u[i]*u[j] - compensation[i*d+j];
                double updated = s[i*d+j] + term;
                compensation[i*d+j] = (updated - s[i*d+j]) - term;
                s[i*d+j] = updated;
            }
    }
    if (!finite_array(cov, d*d)) return -1;
    /* Check either population or sample covariance before radial lift. */
    int population = 1, sample = n > 1;
    for (int i = 0; i < d; i++)
        for (int j = 0; j <= i; j++) {
            s[j*d+i] = s[i*d+j] / n;
            s[i*d+j] = s[j*d+i];
            double v = cov[i*d+j];
            if (fabs(v / n - (i == j)) > 1e-8) population = 0;
            if (sample && fabs(v / (n-1) - (i == j)) > 1e-8) sample = 0;
        }
    double q[AREA], b[AREA], h[AREA], l[AREA], poly[DIM];
    if (cw_tower(d, s, e, q, b)) return -1;
    for (int i = 0; i < d; i++) {
        poly[i] = b[(d-1)*d+i];
        for (int m = d-2; m >= 0; m--) poly[i] = poly[i] * lambda + b[m*d+i];
        for (int j = 0; j < d; j++) h[i*d+j] = (i == j) + lambda*s[i*d+j];
    }
    if (factor(d, h, 0, l)) return -1;
    double det = 1, sq = 0, error = 0, energy = 0, total = 0;
    for (int i = 0; i < d; i++) det *= l[i*d+i]*l[i*d+i];
    for (int i = 0; i < d*d; i++) sq += s[i]*s[i];
    for (size_t k = 0; k < n; k++) {
        lift(d, x + k*d, eps, u);
        double y[DIM], direct = 0, expanded = 0;
        for (int i = 0; i < d; i++) {
            double v = u[i], component = 0;
            for (int j = 0; j < i; j++) v -= l[i*d+j]*y[j];
            y[i] = v / l[i*d+i];
            direct += y[i]*y[i];
            for (int j = 0; j < d; j++) component += q[j*d+i]*u[j];
            expanded += poly[i]*component*component;
        }
        double left = det*direct;
        error += (left - expanded)*(left - expanded);
        energy += left*left;
        total += direct;
    }
    stats[0] = sq ? e[1]*e[1] / (d*sq) : 0;
    stats[1] = energy ? sqrt(error / energy) : 0;
    stats[2] = total / n;
    stats[3] = population || sample;
    return finite_array(stats, 4) ? 0 : -1;
}

/* Degree-ten sign map x * sum_j w_j / (x^2 + p_j). The complementary
   modulus and interval update follow hist0ria benchmarks_wave3. */
typedef struct {
    double p[5], w[5], low, high;
} SignMap;

static double sign_value(const SignMap *map, double x)
{
    double sum = 0;
    for (int i = 0; i < 5; i++) sum += map->w[i] / (x*x + map->p[i]);
    return x*sum;
}

static int zolotarev(double lo, double hi, SignMap *map)
{
    if (!(0 < lo && lo <= hi && hi <= 2)) return -1;
    /* Reuse one Landen descent for all five elliptic amplitudes. */
    double ell = lo / hi, a = 1, b = ell, ratio[32];
    int depth = 0;
    while (a - b > 2*DBL_EPSILON*a) {
        if (depth >= 32) return -1;
        ratio[depth++] = (a - b) / (a + b);
        double next = sqrt(a*b);
        a = (a + b) * 0.5;
        b = next;
    }
    double peak = 1, nodes[10];
    for (int i = 1; i <= 5; i++) {
        double angle = ldexp(acos(-1.0) * (i / 10.0), depth-1);
        for (int j = depth-1; j >= 0; j--)
            angle = (angle + asin(ratio[j] * sin(angle))) * 0.5;
        double sn = sin(angle), cn = cos(angle);
        if (i == 1) peak = ell / hypot(cn, ell*sn);
        double t = ell*sn / cn;
        nodes[i] = t*t;
        if (i < 5) nodes[10-i] = ell*ell / nodes[i];
    }
    /* Odd nodes are poles, even nodes zeros in the product formula. */
    for (int i = 0; i < 5; i++) {
        double p = nodes[2*i+1], w = 1;
        for (int j = 1; j < 10; j++) {
            if (j % 2 == 0) w *= nodes[j] - p;
            else if (j != 2*i+1) w /= nodes[j] - p;
        }
        if (!(p > 0 && w > 0 && isfinite(w) && isfinite(p))) return -1;
        map->p[i] = p;
        map->w[i] = w;
    }
    double left = sign_value(map, ell), right = sign_value(map, peak);
    double scale = 2 / (left + right);
    if (!(scale > 0 && isfinite(scale))) return -1;
    map->low = fmin(scale * left, 1);
    map->high = 2 - map->low;
    for (int i = 0; i < 5; i++) {
        map->w[i] *= hi * scale;
        map->p[i] *= hi * hi;
    }
    return 0;
}

static int rational(int d, const double *h, const SignMap *map, double *out)
{
    double l[AREA], u[AREA];
    memset(out, 0, (size_t)d*(size_t)d*sizeof(*out));
    for (int p = 0; p < 5; p++) {
        if (factor(d, h, map->p[p], l)) return -1;
        triangular_solve(d, l, u);
        /* (H + pI)^(-1) = U^T U. */
        for (int k = 0; k < d; k++)
            for (int i = 0; i <= k; i++) {
                double v = map->w[p] * u[k*d+i];
                for (int j = 0; j <= i; j++) out[i*d+j] += v * u[k*d+j];
            }
    }
    for (int i = 0; i < d; i++)
        for (int j = 0; j < i; j++) out[j*d+i] = out[i*d+j];
    return 0;
}

static void symmetrize(int d, double *x)
{
    for (int i = 0; i < d; i++)
        for (int j = 0; j < i; j++)
            x[i*d+j] = x[j*d+i] = (x[i*d+j] + x[j*d+i])*0.5;
}

int cw_z10(int d, const double *s, double ridge, double *w)
{
    if (!symmetric(d, s) || !w || !(ridge > 0 && isfinite(ridge))) return -1;
    double h[AREA] = {0}, x[AREA], y[AREA], gram[AREA], bound = ridge;
    for (int i = 0; i < d; i++) {
        double row = 0;
        for (int j = 0; j < d; j++) {
            h[i*d+j] = s[i*d+j] + (i == j ? ridge : 0);
            row += fabs(h[i*d+j]);
        }
        bound = fmax(bound, row);
    }
    for (int i = 0; i < d*d; i++) h[i] /= bound;
    SignMap first, second;
    if (zolotarev(sqrt(ridge / bound), 1, &first) ||
        zolotarev(first.low, first.high, &second) ||
        rational(d, h, &first, x)) return -1;
    product(d, h, x, y);
    product(d, x, y, gram);
    symmetrize(d, gram);
    if (rational(d, gram, &second, h)) return -1;
    product(d, h, x, w);
    symmetrize(d, w);
    double scale = 1 / sqrt(bound);
    for (int i = 0; i < d*d; i++) w[i] *= scale;
    return finite_array(w, d*d) ? 0 : -1;
}

/* Relative spectra are unchanged by substituting L^(-1) for A^(-1/2)
   when A = L L^T. The two whitening maps differ by an orthogonal factor. */
static int relative(int d, const double *l, const double *b, double *xi,
                    double *midpoint)
{
    double u[AREA], tmp[AREA], a[AREA], q[AREA], ev[DIM];
    triangular_solve(d, l, u);
    product(d, u, b, tmp);
    for (int i = 0; i < d; i++)
        for (int j = 0; j <= i; j++) {
            double sum = 0;
            for (int k = 0; k <= j; k++) sum += tmp[i*d+k] * u[j*d+k];
            a[i*d+j] = a[j*d+i] = sum;
        }
    if (principal_axes(d, a, ev, midpoint ? q : NULL)) return -1;
    for (int k = 0; k < d; k++) {
        if (!(ev[k] > 0)) return -1;
        xi[k] = 0.5*log(ev[k]);
    }
    if (midpoint) {
        /* L Q diag(sqrt(ev)) Q^T L^T. */
        product(d, l, q, tmp);
        for (int k = 0; k < d; k++) ev[k] = sqrt(ev[k]);
        for (int i = 0; i < d; i++)
            for (int j = 0; j <= i; j++) {
                double sum = 0;
                for (int k = 0; k < d; k++) sum += tmp[i*d+k] * ev[k] * tmp[j*d+k];
                midpoint[i*d+j] = midpoint[j*d+i] = sum;
            }
    }
    return 0;
}

static double mean_square(int d, const double *xi)
{
    double result = 0;
    for (int i = 0; i < d; i++) result += xi[i]*xi[i];
    return result / d;
}

int cw_distance(int d, const double *a, const double *c, double *out)
{
    double l[AREA], xi[DIM];
    if (!out || !symmetric(d, a) || !symmetric(d, c) || factor(d, a, 0, l) ||
        relative(d, l, c, xi, NULL)) return -1;
    *out = sqrt(mean_square(d, xi));
    return 0;
}

static double log_volume(int d, const double *l)
{
    double total = 0;
    for (int i = 0; i < d; i++) total += log(l[i*d+i]);
    return total / d;
}

/* Twice the integral of mean (|xi|-s)_+, using its exact breakpoints. */
static double tail_integral(int d, const double *xi)
{
    double total = 0, left = 0;
    for (;;) {
        double right = INFINITY;
        for (int i = 0; i < d; i++)
            if (fabs(xi[i]) > left) right = fmin(right, fabs(xi[i]));
        if (!isfinite(right)) break;
        for (int i = 0; i < d; i++)
            if (fabs(xi[i]) > left) total += (2*fabs(xi[i]) - left - right)*(right - left);
        left = right;
    }
    return total / d;
}

int cw_cat(int d, const double *a, const double *c, const double *z,
           double *metrics)
{
    if (!metrics || !symmetric(d, a) || !symmetric(d, c) || !symmetric(d, z)) return -1;
    double l[AREA], mid[AREA], chord[AREA] = {0}, xi[DIM];
    if (factor(d, a, 0, l) || relative(d, l, c, xi, mid)) return -1;
    double va = log_volume(d, l), ac2 = mean_square(d, xi);
    double gain = 0, loss = 0;
    for (int i = 0; i < d; i++) {
        gain += fmax(0, xi[i]);
        loss += fmax(0, -xi[i]);
    }
    if (factor(d, c, 0, l)) return -1;
    double vc = log_volume(d, l);
    metrics[0] = gain / d;
    metrics[1] = loss / d;
    metrics[2] = vc - va;
    metrics[3] = vc != va ? (gain + loss) / (d*fabs(vc - va))
                          : (gain + loss > 0 ? INFINITY : 1);
    metrics[4] = sqrt(ac2);
    metrics[5] = fabs(tail_integral(d, xi) - ac2);
    if (factor(d, z, 0, l) || relative(d, l, a, xi, NULL)) return -1;
    double za2 = mean_square(d, xi);
    if (relative(d, l, c, xi, NULL)) return -1;
    double zc2 = mean_square(d, xi);
    if (relative(d, l, mid, xi, NULL)) return -1;
    metrics[6] = 0.5*(za2+zc2) - 0.25*ac2 - mean_square(d, xi);
    if (factor(d, mid, 0, l)) return -1;
    double vm = log_volume(d, l);
    metrics[7] = fabs(vm - 0.5*(va + vc));
    for (int i = 0; i < d*d; i++) chord[i] = 0.5*(a[i] + c[i]);
    if (factor(d, chord, 0, l)) return -1;
    metrics[8] = log_volume(d, l) - vm;
    return finite_array(metrics, 3) && finite_array(metrics+4, 5) ? 0 : -1;
}
