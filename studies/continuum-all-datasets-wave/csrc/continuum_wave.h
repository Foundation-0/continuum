#ifndef CONTINUUM_WAVE_H
#define CONTINUUM_WAVE_H

#include <stdint.h>
#include "geometry.h"
#include "spectral.h"

/* Row-major matrices with distinct input and output buffers. Zero means success.
   The dense kernel accepts stochastic rows, with or without a self atom. */
int cw_smooth(int n, int d, const double *x, const double *g,
              double *hc, double *sharp, double *linear);

/* Fixed-point units 2^-f, integer factors U[n,r], V[r,d], Z = UV / 2^b.
   stats: plain SSE, wrapped SSE, nonzero count, sparse bits. */
int cw_wrap(int n, int d, int r, int f, int b, int q, const int64_t *y,
            const int64_t *u, const int64_t *v, int64_t *z, int64_t *g,
            int64_t *e, uint64_t *stats);
/* Fit plain and modular factors separately. Return the plain SSE and the
   modular arm's SSE, nonzero count and sparse bits, in that order. */
int cw_fit(int n, int d, int r, int f, int b, int q, const int64_t *y,
           uint64_t *stats);
/* Skip the plain refit for permutations. stats[0] uses the modular factors. */
int cw_fit_modular(int n, int d, int r, int f, int b, int q, const int64_t *y,
                   uint64_t *stats);
/* Certified only for shared-index products with exact cut rank r. */
double cw_rank_bound(int r, int b, int q, double mse);

/* Each null table includes the observed row at offset zero.
   cols = radial anisotropy, lag coherence, negative L1/L2, Haar PR/d drift.
   aux = CAT distance, HC and quadratic errors, wrapped relative MSE.
   cw_aux accepts a separate ordered h-row smoother panel and m-row codec panel. */
int cw_nulls(int n, int d, const double *x, int draws, uint64_t seed, double *out);
int cw_aux(int n, int d, const double *x, int h, const double *panel,
           const double *g1, const double *g2, int m, const int64_t *y,
           int draws, uint64_t seed, double *out);
int cw_haar(int d, uint64_t seed, double *q);

#endif
