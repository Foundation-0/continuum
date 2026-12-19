#include "spectral.h"
#include <math.h>
#include <stddef.h>

/* GCC and Clang supply checked signed products beyond the C11 type widths. */
__extension__ typedef __int128 wide;
enum { LIMIT = 32 };

int wave_ldl(const int64_t *a, int n)
{
    if (!a || n < 1 || n > LIMIT) return -1;
    wide b[LIMIT][LIMIT];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            if (a[n*i+j] != a[n*j+i]) return -1;
            b[i][j] = a[n*i+j];
        }
    }

    /* Bareiss scaling of successive Schur complements. The pivots in
     * ordinary LDL are pivot / previous. A zero diagonal is admissible
     * only for a zero residual row, which can be deleted without pivoting. */
    wide previous = 1;
    for (int k = 0; k < n; ++k) {
        wide pivot = b[k][k];
        if (pivot < 0) return 0;
        if (!pivot) {
            for (int i = k+1; i < n; ++i)
                if (b[i][k]) return 0;
            continue;
        }
        for (int i = k+1; i < n; ++i) {
            for (int j = k+1; j <= i; ++j) {
                wide first, second, numerator;
                if (__builtin_mul_overflow(pivot, b[i][j], &first) ||
                    __builtin_mul_overflow(b[i][k], b[j][k], &second) ||
                    __builtin_sub_overflow(first, second, &numerator)) return -2;
                if (numerator % previous != 0) return -1;
                b[i][j] = numerator / previous;
            }
        }
        previous = pivot;
    }
    return 1;
}

/* Zero extension gives the Gram of shifted columns. For the monomials
 * (1,z,...,z^lag) the harmonic h is the sum of the m-h blocks above
 * diagonal h. This Bartlett taper is essential: cutting off an untapered
 * autocorrelation series at an arbitrary lag need not preserve positivity. */
static int lift(const int64_t *x, int n, int d, int lag, int trace,
                int64_t *gram, int64_t *coeff)
{
    if (!x || !gram || !coeff || lag < 0 || lag >= n || lag >= LIMIT ||
        d < 1 || d > 64 || (size_t)n > SIZE_MAX / sizeof *x / (size_t)d) return -1;
    const int m = lag + 1;
    const int width = trace ? 1 : d;
    const int order = width*m;
    if (order > LIMIT) return -1;
    for (int h = 0; h < m; ++h) {
        for (int i = 0; i < width; ++i) {
            for (int j = 0; j < width; ++j) {
                int64_t correlation = 0;
                for (int t = 0; t < n-h; ++t) {
                    const int64_t *left = x + (size_t)t*d;
                    const int64_t *right = x + (size_t)(t+h)*d;
                    for (int k = 0; k < (trace ? d : 1); ++k) {
                        int64_t term;
                        if (__builtin_mul_overflow(left[i+k], right[j+k], &term) ||
                            __builtin_add_overflow(correlation, term, &correlation)) return -2;
                    }
                }
                if (__builtin_mul_overflow(correlation, m-h,
                                           &coeff[(h*width+i)*width+j])) return -2;
                for (int s = 0; s < m-h; ++s) {
                    int row = s*width+i, col = (s+h)*width+j;
                    gram[row*order+col] = gram[col*order+row] = correlation;
                }
            }
        }
    }
    int result = wave_ldl(gram, order);
    return result == 1 ? 0 : (result == 0 ? -1 : result);
}

int wave_matrix_spectrum(const int64_t *x, int n, int d, int lag,
                         int64_t *gram, int64_t *coeff)
{
    return lift(x, n, d, lag, 0, gram, coeff);
}

int wave_spectrum(const int64_t *x, int n, int d, int lag,
                  int64_t *gram, int64_t *coeff, double *stats)
{
    if (!stats) return -1;
    int result = lift(x, n, d, lag, 1, gram, coeff);
    if (result) return result;
    if (!coeff[0]) return -1;

    /* Find the greatest integer g with Gram >= g I. Since the monomial
     * vector has squared norm m on the unit circle, P >= m*g everywhere. */
    const int m = lag+1;
    int64_t shifted[LIMIT*LIMIT], lo = 0, hi = gram[0];
    for (int i = 0; i < m*m; ++i) shifted[i] = gram[i];
    while (lo < hi) {
        int64_t mid = hi - (hi-lo)/2;
        for (int i = 0; i < m; ++i) shifted[i*m+i] = gram[0]-mid;
        result = wave_ldl(shifted, m);
        if (result < 0) return result;
        if (result) lo = mid;
        else hi = mid-1;
    }
    stats[0] = (double)lo / gram[0];

    /* Grid extrema describe shape. They do not establish the sign. */
    stats[1] = INFINITY;
    stats[2] = -INFINITY;
    stats[3] = 0;
    const double step = acos(-1.0)/2048;
    for (int h = 1; h < m; ++h) {
        double rho = (double)coeff[h] / coeff[0];
        stats[3] += rho*rho;
    }
    for (int k = 0; k <= 2048; ++k) {
        double value = 1;
        for (int h = 1; h < m; ++h)
            value += 2.0 * coeff[h] * cos(step*k*h) / coeff[0];
        stats[1] = fmin(stats[1], value);
        stats[2] = fmax(stats[2], value);
    }
    return 0;
}
