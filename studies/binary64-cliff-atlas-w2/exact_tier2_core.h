#ifndef EXACT_TIER2_CORE_H
#define EXACT_TIER2_CORE_H

/*
 * Pure ISO C11 Zero-Float Exact Tier-2 Certification Core.
 *
 * Strictly zero floating-point types or arithmetic (no float/double/math.h),
 * zero dynamic heap allocation (no malloc/calloc/realloc/free), and zero
 * compiler extensions (no __int128; strict -std=c11 -pedantic-errors).
 */

#include <stddef.h>
#include <stdint.h>

#define T2_BI_LIMBS 384
#define T2_MAX_DENSE_N 16
#define T2_MAX_DEG 6
#define T2_MAX_BUS 128
#define T2_MAX_EDGES 256

/* Verdict codes (shared across Tier 1 and Tier 2) */
#define VERDICT_SAFE_SPD 1
#define VERDICT_UNSAFE_UNSTABLE 2
#define VERDICT_SAFE_CONTINUOUS_WINDOW 3
#define VERDICT_UNSAFE_BREACH 4
#define VERDICT_SAFE_PRE_NOSE 5
#define VERDICT_UNSAFE_PAST_NOSE 6
#define VERDICT_SINGULAR_BOUNDARY 7

typedef struct {
    int sign; /* -1, 0, +1 */
    int len;  /* number of active 32-bit limbs */
    uint32_t d[T2_BI_LIMBS];
} BigInt;

typedef struct {
    BigInt num;
    BigInt den; /* always > 0, coprime with num */
} Rat;

typedef struct {
    uint32_t h[8];
    uint64_t total_len;
    uint8_t buf[64];
    size_t buf_len;
} Sha256Ctx;

typedef struct {
    int n_pos;
    int n_zero;
    int n_neg;
} Inertia;

typedef struct {
    int u;
    int v;
    Rat w;
} SparseEdge;

/* Fail-closed abort */
void t2_fail(const char *msg);
void t2_fail_case(const char *cid, const char *msg);

/* Streaming FIPS 180-4 SHA-256 */
void t2_sha256_init(Sha256Ctx *ctx);
void t2_sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t len);
void t2_sha256_final_hex(Sha256Ctx *ctx, char out_hex[65]);

/* BigInt operations */
void bi_zero(BigInt *a);
void bi_from_i64(BigInt *a, int64_t v);
void bi_from_u64(BigInt *a, uint64_t v);
int bi_is_zero(const BigInt *a);
int bi_cmp_abs(const BigInt *a, const BigInt *b);
int bi_cmp(const BigInt *a, const BigInt *b);
void bi_neg(BigInt *a);
void bi_add(BigInt *out, const BigInt *a, const BigInt *b);
void bi_sub(BigInt *out, const BigInt *a, const BigInt *b);
void bi_mul(BigInt *out, const BigInt *a, const BigInt *b);
void bi_shl(BigInt *out, const BigInt *a, int bits);
void bi_shr(BigInt *out, const BigInt *a, int bits);
void bi_divmod(BigInt *q, BigInt *r, const BigInt *a, const BigInt *b);
void bi_gcd(BigInt *out, const BigInt *a, const BigInt *b);
int bi_parse_dec(BigInt *out, const char *s);

/* Exact Rational operations */
void rat_zero(Rat *r);
void rat_from_i64(Rat *r, int64_t v);
void rat_from_bi(Rat *r, const BigInt *num, const BigInt *den);
void rat_reduce(Rat *r);
void rat_add(Rat *out, const Rat *a, const Rat *b);
void rat_sub(Rat *out, const Rat *a, const Rat *b);
void rat_mul(Rat *out, const Rat *a, const Rat *b);
void rat_div(Rat *out, const Rat *a, const Rat *b);
int rat_cmp(const Rat *a, const Rat *b);
int rat_parse(Rat *out, const char *tok);

/* Exact IEEE-754 binary64 checks and bit-unpacking (zero float types) */
int t2_rat_is_exact_bin64(const Rat *r);
int t2_bin64_bits_to_rat(uint64_t bits, Rat *out);

/* Tier-2 Exact Oracle 1: Symmetric block-LDL^T (1x1 D1 and 2x2 hyperbolic B2) */
int t2_sym_inertia_ldlt(int n, const Rat *A, int stride, Inertia *out);

/* Tier-2 Exact Oracle 2: Faddeev-LeVerrier + Sturm-Habicht inertia (n <= 5) */
int t2_sym_inertia_sturm(int n, const Rat *A, int stride, Inertia *out);

/* Tier-2 Exact Oracle 3: Primitive integer Sturm-Habicht root count on (a, b) */
int t2_poly_eval_sign_rat(int deg, const BigInt coeff[T2_MAX_DEG + 1], const Rat *x);
int t2_sturm_roots_open_interval(int deg, const BigInt coeff[T2_MAX_DEG + 1],
                                 const Rat *lo, const Rat *hi);
int t2_orbital_certify_poly(int deg, const BigInt coeff[T2_MAX_DEG + 1],
                            const Rat *t0, const Rat *t1);
int t2_orbital_certify_cov(const Rat r0[3], const Rat v0[3], const Rat c2[3],
                           const Rat *Sigma, const Rat *tau2,
                           const Rat *t0, const Rat *t1);

/* Tier-2 Exact Oracle 4: 2-bus rectangular AC-PF discriminant + Krawczyk check */
int t2_acpf_2bus_certify(const Rat *v_sq, const Rat *p_load, const Rat *q_load,
                         const Rat *g_line, const Rat *b_line);

/* Tier-2 Exact Oracle 5: Sparse DC M-matrix spanning tree & Rank-1 Kron corridor */
int t2_dc_mmatrix_certify(int n_bus, int n_edges, const SparseEdge *edges,
                          const int *parents);
int t2_kron_corridor_certify(int n_bus, int n_base_edges, const SparseEdge *base_edges,
                             const int *parents, int target_u, int target_v,
                             const Rat *w_edge, const Rat x_sol[T2_MAX_BUS]);

#endif /* EXACT_TIER2_CORE_H */
