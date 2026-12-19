#ifndef CONTINUUM_SPECTRAL_H
#define CONTINUUM_SPECTRAL_H

#include <stdint.h>

/* All buffers are disjoint and row-major. A negative result means invalid
 * input (-1) or arithmetic overflow (-2), never a positivity certificate.
 * For a symmetric n x n integer matrix (1 <= n <= 32), return 1 if positive
 * semidefinite and 0 if indefinite or negative. */
int wave_ldl(const int64_t *a, int n);

/* Integer sequence x[n,d]. Let m = lag+1 <= min(n,32). The trace
 * autocorrelation lift returns Gram[m,m], coeff[m] and stats[4]:
 * certified lower bound, grid minimum, grid maximum (all divided by
 * coeff[0]) and sum of squared normalized positive-lag coefficients.
 * Success is 0. A zero sequence has no normalized spectrum. */
int wave_spectrum(const int64_t *x, int n, int d, int lag,
                  int64_t *gram, int64_t *coeff, double *stats);

/* Matrix-valued variant with m*d <= 32. Gram[m*d,m*d], coeff[m,d,d].
 * The negative harmonics are transposes. Success is 0. */
int wave_matrix_spectrum(const int64_t *x, int n, int d, int lag,
                         int64_t *gram, int64_t *coeff);

#endif
