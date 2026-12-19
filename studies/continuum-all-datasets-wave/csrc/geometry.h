#ifndef CONTINUUM_GEOMETRY_H
#define CONTINUUM_GEOMETRY_H

#include <stddef.h>

/* All arrays are dense row-major doubles. Use disjoint input and output
   storage. Return 0 on success, -1 on invalid input or numerical failure.
   Matrix order d is in [1,64]. */

/* For a PSD matrix S return e[0..d] and the entire adjugate tower in a
   common orthonormal basis. B_m = Q diag(b[m,:]) Q^T, 0 <= m < d. */
int cw_tower(int d, const double *s, double *e, double *q, double *b);

/* Lift n x d cloud x with eps > 0. Output covariance s[d,d], e[d+1] and
   stats = {PR/d, Thomson relative error, mean DtN, raw whitening flag}. */
int cw_caelis(size_t n, int d, const double *x, double eps, double lambda,
              double *s, double *e, double *stats);

/* Two degree-ten sign iterations for (S + ridge I)^(-1/2), S PSD.
   Bound the spectrum with the positive ridge and the infinity norm. */
int cw_z10(int d, const double *s, double ridge, double *w);

/* Three SPD presentations give per-dimension gains and losses, volume
   difference, cancellation ratio (+inf if nonzero changes exactly cancel),
   RMS distance, absolute tail-integral error, midpoint excess, absolute
   midpoint volume drift and chord volume inflation, in metrics[0..8]. */
int cw_distance(int d, const double *a, const double *c, double *out);
int cw_cat(int d, const double *a, const double *c, const double *z,
           double *metrics);

#endif
