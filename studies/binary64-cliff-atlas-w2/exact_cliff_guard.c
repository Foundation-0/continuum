/*
 * Adaptive Two-Tier Fast-Float -> Exact-Escalation Guard & Certifier (ISO C11).
 *
 * Tier 1 (Fast Guard, binary64):
 *   - Dense symmetric / Kron corridor / DC M-matrix: Rump shifted-Cholesky
 *     SPD certificate (A - alpha*I = L*L^T) + certified Rayleigh-quotient
 *     negative witness (v^T A v < -16*(n+2)*u*|v|^T|A||v|).
 *   - 2-bus rectangular AC-PF: rigorous float64 discriminant interval.
 *   - Continuous-time orbital conjunction: certified point-sample witness
 *     + 4-subinterval Bernstein polynomial lower-bound enclosure.
 *
 * Tier 2 (Zero-Float Exact Escalation, exact_tier2_core.c):
 *   - Automatically triggered ONLY inside the Wilkinson discriminant tube.
 *   - Zero float/double/math.h, zero heap allocation, exact arbitrary-precision
 *     rational block-LDL^T, Faddeev-LeVerrier + Sturm-Habicht, exact Rank-1
 *     Kron resistance certificate, and exact Sturm-Habicht root isolation.
 *
 * Modes:
 *   --verify <manifest>              Exact verification + fail-closed Tier-1/Tier-2
 *                                    cross-check (byte-identical JSON to Python).
 *   --guard-report <manifest>        Full Tier-1 vs Tier-2 escalation telemetry JSON.
 *   --bench-latency <manifest> [rep] Operational latency benchmark on Suite S5.
 */

#include "exact_tier2_core.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_GRIDS 16
#define MAX_SUITES 32
#define LINE_BUF_CAP 65536
#define MAX_S5_MATS 1050
#define S5_MAX_DIM 32

#define TIER1_ESCALATE 0
#define UNIT_ROUNDOFF 1.11022302462515654042e-16 /* 2^-53 */

typedef struct {
    char id[64];
    int n_bus;
    int n_base_edges;
    int target_u;
    int target_v;
    int parents[T2_MAX_BUS];
    SparseEdge base_edges[T2_MAX_EDGES];
    Rat x_sol[T2_MAX_BUS];
    Rat r_eff;
    double base_mat[T2_MAX_BUS][T2_MAX_BUS]; /* reduced (n_bus-1) x (n_bus-1) */
} GridDef;

typedef struct {
    char name[64];
    int total;
    int tier1_fast;
    int tier2_esc;
    int flips;
} SuiteStat;

typedef struct {
    int total_cases;
    int silent_flips;
    int tier1_fast_total;
    int tier2_esc_total;
    int n_suites;
    SuiteStat suites[MAX_SUITES];
    int verdict_counts[8]; /* indexed by VERDICT_* (1..7) */
    int tube_bin_total[12];
    int tube_bin_esc[12];
    char verdict_sha256[65];
} RunStats;

typedef struct {
    int grid_idx;
    int n_red;
    double w_edge_f64;
    uint64_t w_edge_bits;
    int expected_verdict;
    double mat[S5_MAX_DIM][S5_MAX_DIM];
} S5BenchItem;

static GridDef g_grids[MAX_GRIDS];
static int g_num_grids = 0;

static char g_line[LINE_BUF_CAP];
static Rat g_dense_A[T2_MAX_DENSE_N][T2_MAX_DENSE_N];
static double g_f64_mat[T2_MAX_BUS][T2_MAX_BUS];
static double g_f64_L[T2_MAX_BUS][T2_MAX_BUS];
static SparseEdge g_dc_edges[T2_MAX_EDGES];

/* Latency benchmark storage (static BSS, zero heap) */
static S5BenchItem g_s5_items[MAX_S5_MATS];
static int g_s5_count = 0;
static volatile int g_bench_sink = 0;

static const char *verdict_name(int v) {
    switch (v) {
        case VERDICT_SAFE_SPD: return "SAFE_SPD";
        case VERDICT_UNSAFE_UNSTABLE: return "UNSAFE_UNSTABLE";
        case VERDICT_SAFE_CONTINUOUS_WINDOW: return "SAFE_CONTINUOUS_WINDOW";
        case VERDICT_UNSAFE_BREACH: return "UNSAFE_BREACH";
        case VERDICT_SAFE_PRE_NOSE: return "SAFE_PRE_NOSE";
        case VERDICT_UNSAFE_PAST_NOSE: return "UNSAFE_PAST_NOSE";
        case VERDICT_SINGULAR_BOUNDARY: return "SINGULAR_BOUNDARY";
        default: return "UNKNOWN";
    }
}

static int parse_verdict_name(const char *s) {
    if (strcmp(s, "SAFE_SPD") == 0) return VERDICT_SAFE_SPD;
    if (strcmp(s, "UNSAFE_UNSTABLE") == 0) return VERDICT_UNSAFE_UNSTABLE;
    if (strcmp(s, "SAFE_CONTINUOUS_WINDOW") == 0) return VERDICT_SAFE_CONTINUOUS_WINDOW;
    if (strcmp(s, "UNSAFE_BREACH") == 0) return VERDICT_UNSAFE_BREACH;
    if (strcmp(s, "SAFE_PRE_NOSE") == 0) return VERDICT_SAFE_PRE_NOSE;
    if (strcmp(s, "UNSAFE_PAST_NOSE") == 0) return VERDICT_UNSAFE_PAST_NOSE;
    if (strcmp(s, "SINGULAR_BOUNDARY") == 0) return VERDICT_SINGULAR_BOUNDARY;
    return 0;
}

static int find_grid(const char *gid) {
    for (int i = 0; i < g_num_grids; ++i) {
        if (strcmp(g_grids[i].id, gid) == 0) {
            return i;
        }
    }
    return -1;
}

static void copy_token_strict(char *dst, size_t cap, const char *src, const char *what) {
    size_t len = strlen(src);
    if (len == 0 || len >= cap) {
        t2_fail(what);
    }
    memcpy(dst, src, len + 1);
}

static SuiteStat *get_or_add_suite(RunStats *st, const char *sname) {
    for (int i = 0; i < st->n_suites; ++i) {
        if (strcmp(st->suites[i].name, sname) == 0) {
            return &st->suites[i];
        }
    }
    if (st->n_suites >= MAX_SUITES) {
        t2_fail("Exceeded MAX_SUITES");
    }
    SuiteStat *s = &st->suites[st->n_suites++];
    memset(s, 0, sizeof(*s));
    copy_token_strict(s->name, sizeof(s->name), sname, "Suite name length out of bounds");
    return s;
}

/* ========================================================================= */
/* Bit-Exact Binary64 Conversion from Verified Binary64 Rat                  */
/* ========================================================================= */

static int bi_ctz_pub(const BigInt *a) {
    if (a->sign == 0) return 0;
    int tz = 0;
    for (int i = 0; i < a->len; ++i) {
        if (a->d[i] == 0u) {
            tz += 32;
        } else {
            uint32_t w = a->d[i];
            while ((w & 1u) == 0u) {
                w >>= 1;
                tz++;
            }
            break;
        }
    }
    return tz;
}

static double rat_to_exact_double(const Rat *r, const char *cid) {
    if (!t2_rat_is_exact_bin64(r)) {
        t2_fail_case(cid, "Input rational is not exact IEEE-754 binary64");
    }
    if (r->num.sign == 0) {
        return 0.0;
    }
    int den_tz = bi_ctz_pub(&r->den);
    BigInt num_abs = r->num;
    num_abs.sign = 1;
    int num_tz = bi_ctz_pub(&num_abs);
    BigInt odd_sig;
    bi_shr(&odd_sig, &num_abs, num_tz);
    if (odd_sig.len > 2) {
        t2_fail_case(cid, "Internal error: odd_sig exceeds 64 bits");
    }
    uint64_t mant = (uint64_t)odd_sig.d[0];
    if (odd_sig.len == 2) {
        mant |= ((uint64_t)odd_sig.d[1] << 32);
    }
    int exp_lsb = num_tz - den_tz;
    double val = ldexp((double)mant, exp_lsb);
    if (r->num.sign < 0) {
        val = -val;
    }
    /* Round-trip bit-level exactness check via Tier-2 zero-float unpacker */
    uint64_t bits = 0;
    memcpy(&bits, &val, sizeof(bits));
    Rat rt;
    if (!t2_bin64_bits_to_rat(bits, &rt) || rat_cmp(&rt, r) != 0) {
        t2_fail_case(cid, "Binary64 round-trip mismatch");
    }
    return val;
}

/* ========================================================================= */
/* Tier-1 Fast Float64 Guard: Symmetric Matrices (Rump + Negative Witness)   */
/* ========================================================================= */

static int tier1_guard_sym_f64(int n, const double *A, int stride) {
    if (n <= 0 || n > T2_MAX_BUS || stride < n) {
        return TIER1_ESCALATE;
    }
    /* 1. O(n) exact diagonal check & trace accumulation (single hot-path branch) */
    double tr = 0.0;
    for (int i = 0; i < n; ++i) {
        double aii = A[i * stride + i];
        if (!(aii > 0.0 && aii <= 1e140)) {
            if (aii < 0.0) {
                /* Exact witness e_i^T A e_i = A[i][i] < 0 (zero rounding!) */
                return VERDICT_UNSAFE_UNSTABLE;
            }
            if (aii == 0.0) {
                for (int j = 0; j < n; ++j) {
                    double aij = A[i * stride + j];
                    if (!isfinite(aij)) return TIER1_ESCALATE;
                    if (j != i && aij != 0.0) {
                        return VERDICT_UNSAFE_UNSTABLE;
                    }
                }
            }
            return TIER1_ESCALATE;
        }
        tr += aii;
    }
    if (!(tr > 1e-280 && tr <= 1e140)) {
        return TIER1_ESCALATE;
    }

    /* 2. Rump shifted-Cholesky: B = A - alpha*I, alpha = 8*(n+2)*u*tr.
     * Since 0 < akk <= tr <= 1e140, alpha >= 24*u*akk guarantees fl(akk - alpha) <= akk - 0.9*alpha.
     * By Rump (2006) Lemma 2.1, every piv > 1e-280 implies ||L||_F^2 <= (1 + 2*n*u)*tr automatically,
     * so backward error ||E||_2 <= gamma_{n+1}*||L||_F^2 < 0.2*alpha < lambda_min(A - B).
     * NaN/Inf/huge off-diagonals propagate monotonically into sum -> piv -> !(piv > 1e-280). */
    const double alpha = 8.0 * (double)(n + 2) * UNIT_ROUNDOFF * tr;
    if (!(alpha > 1e-290 && isfinite(alpha))) {
        return TIER1_ESCALATE;
    }

    int fail_k = -1;
    double fail_piv = 0.0;
    for (int k = 0; k < n; ++k) {
        double bkk = A[k * stride + k] - alpha;
        double sum = 0.0;
        for (int j = 0; j < k; ++j) {
            double lkj = g_f64_L[k][j];
            sum += lkj * lkj;
        }
        double piv = bkk - sum;
        if (!(piv > 1e-280)) {
            fail_k = k;
            fail_piv = piv;
            break;
        }
        double lkk = sqrt(piv);
        g_f64_L[k][k] = lkk;
        double inv_lkk = 1.0 / lkk;
        for (int i = k + 1; i < n; ++i) {
            double s = A[i * stride + k];
            for (int j = 0; j < k; ++j) {
                s -= g_f64_L[i][j] * g_f64_L[k][j];
            }
            g_f64_L[i][k] = s * inv_lkk;
        }
    }

    if (fail_k == -1) {
        return VERDICT_SAFE_SPD;
    }

    /* 3. Shifted Cholesky failed at fail_k:
     * If fail_piv > -2*alpha (or NaN), we are inside the Wilkinson discriminant tube ->
     * escalate immediately to Tier-2 without wasted O(n^2) Rayleigh work! */
    if (fail_k <= 0 || !(fail_piv <= -2.0 * alpha)) {
        return TIER1_ESCALATE;
    }
    /* Construct candidate negative witness v for clearly negative pivot */
    double v[T2_MAX_BUS];
    v[fail_k] = 1.0;
    for (int j = fail_k - 1; j >= 0; --j) {
        double s = -g_f64_L[fail_k][j];
        for (int m = j + 1; m < fail_k; ++m) {
            s -= g_f64_L[m][j] * v[m];
        }
        double denom = g_f64_L[j][j];
        if (!isfinite(denom) || fabs(denom) <= 1e-140) {
            return TIER1_ESCALATE;
        }
        v[j] = s / denom;
        if (!isfinite(v[j])) {
            return TIER1_ESCALATE;
        }
    }
    double vmax = 0.0;
    for (int i = 0; i <= fail_k; ++i) {
        double av = fabs(v[i]);
        if (av > vmax) vmax = av;
    }
    if (!isfinite(vmax) || vmax <= 1e-200) {
        return TIER1_ESCALATE;
    }
    for (int i = 0; i <= fail_k; ++i) {
        v[i] /= vmax;
    }

    /* Rigorous symmetric a posteriori Rayleigh check: q = v^T A v < -16*(n+2)*u * |v|^T |A| |v| */
    double q = 0.0;
    double b = 0.0;
    for (int i = 0; i <= fail_k; ++i) {
        double vi = v[i];
        double avi = fabs(vi);
        double aii = A[i * stride + i];
        q += aii * vi * vi;
        b += fabs(aii) * avi * avi;
        double row_q = 0.0;
        double row_b = 0.0;
        for (int j = 0; j < i; ++j) {
            double aij = A[i * stride + j];
            if (!isfinite(aij) || fabs(aij) > 1e140) {
                return TIER1_ESCALATE;
            }
            row_q += aij * v[j];
            row_b += fabs(aij) * fabs(v[j]);
        }
        q += 2.0 * vi * row_q;
        b += 2.0 * avi * row_b;
    }
    if (!isfinite(q) || !isfinite(b) || b <= 1e-280) {
        return TIER1_ESCALATE;
    }
    double margin = 16.0 * (double)(n + 2) * UNIT_ROUNDOFF * b;
    if (q < -margin) {
        return VERDICT_UNSAFE_UNSTABLE;
    }
    return TIER1_ESCALATE;
}

/* Raw unguarded float64 Cholesky baseline for S5 operational latency benchmark */
static int raw_unguarded_chol_f64(int n, const double *A, int stride) {
    for (int k = 0; k < n; ++k) {
        double sum = 0.0;
        for (int j = 0; j < k; ++j) {
            double lkj = g_f64_L[k][j];
            sum += lkj * lkj;
        }
        double piv = A[k * stride + k] - sum;
        if (!(piv > 0.0)) {
            return VERDICT_UNSAFE_UNSTABLE;
        }
        double lkk = sqrt(piv);
        g_f64_L[k][k] = lkk;
        double inv_lkk = 1.0 / lkk;
        for (int i = k + 1; i < n; ++i) {
            double s = A[i * stride + k];
            for (int j = 0; j < k; ++j) {
                s -= g_f64_L[i][j] * g_f64_L[k][j];
            }
            g_f64_L[i][k] = s * inv_lkk;
        }
    }
    return VERDICT_SAFE_SPD;
}

/* ========================================================================= */
/* Tier-1 Fast Float64 Guard: 2-Bus Rectangular AC-PF                        */
/* ========================================================================= */

static int tier1_guard_acpf2_f64(double v_sq, double p, double q, double g, double b) {
    if (!isfinite(v_sq) || !isfinite(p) || !isfinite(q) || !isfinite(g) || !isfinite(b)) {
        return TIER1_ESCALATE;
    }
    if (fabs(v_sq) > 1e60 || fabs(p) > 1e60 || fabs(q) > 1e60 ||
        fabs(g) > 1e60 || fabs(b) > 1e60) {
        return TIER1_ESCALATE;
    }
    if (v_sq <= 1e-100) {
        return TIER1_ESCALATE;
    }
    double y2 = g * g + b * b;
    if (!isfinite(y2) || y2 <= 1e-100) {
        return TIER1_ESCALATE;
    }
    double m = y2 * v_sq - 2.0 * (g * p + b * q);
    double m_mag = y2 * v_sq + 2.0 * (fabs(g * p) + fabs(b * q));
    double m_err = 32.0 * UNIT_ROUNDOFF * m_mag;

    double s2 = p * p + q * q;
    double d = m * m - 4.0 * y2 * s2;
    double d_mag = m_mag * m_mag + 4.0 * y2 * s2;
    double d_err = 128.0 * UNIT_ROUNDOFF * d_mag;

    if (!isfinite(m) || !isfinite(d) || !isfinite(d_mag) || d_mag <= 1e-250 || d_mag > 1e250) {
        return TIER1_ESCALATE;
    }
    if (m > m_err && d > d_err) {
        return VERDICT_SAFE_PRE_NOSE;
    }
    if (m < -m_err || d < -d_err) {
        return VERDICT_UNSAFE_PAST_NOSE;
    }
    return TIER1_ESCALATE;
}

/* ========================================================================= */
/* Tier-1 Fast Float64 Guard: Orbital Continuous-Window Bernstein Enclosure  */
/* ========================================================================= */

static double comb_d(int n, int k) {
    static const double tbl[5][5] = {
        {1.0, 0.0, 0.0, 0.0, 0.0},
        {1.0, 1.0, 0.0, 0.0, 0.0},
        {1.0, 2.0, 1.0, 0.0, 0.0},
        {1.0, 3.0, 3.0, 1.0, 0.0},
        {1.0, 4.0, 6.0, 4.0, 1.0}
    };
    return tbl[n][k];
}

static int tier1_guard_orbital_f64(double t0, double t1, double tau2,
                                   const double r0[3], const double v0[3], const double c2[3],
                                   const double *S) {
    if (!isfinite(t0) || !isfinite(t1) || !isfinite(tau2) || !(t1 > t0) || !(tau2 > 0.0)) {
        return TIER1_ESCALATE;
    }
    if (fabs(t0) > 1e15 || fabs(t1) > 1e15 || fabs(tau2) > 1e30) {
        return TIER1_ESCALATE;
    }
    /* Check Sigma is certified SPD in Tier-1 first */
    for (int i = 0; i < 3; ++i) {
        if (!isfinite(r0[i]) || !isfinite(v0[i]) || !isfinite(c2[i]) ||
            fabs(r0[i]) > 1e30 || fabs(v0[i]) > 1e30 || fabs(c2[i]) > 1e30) {
            return TIER1_ESCALATE;
        }
        for (int j = 0; j < 3; ++j) {
            if (!isfinite(S[i * 3 + j]) || fabs(S[i * 3 + j]) > 1e50) {
                return TIER1_ESCALATE;
            }
        }
    }
    if (tier1_guard_sym_f64(3, S, 3) != VERDICT_SAFE_SPD) {
        return TIER1_ESCALATE;
    }

    /* Compute 3x3 adjugate & det with rigorous componentwise magnitude bounds */
    double adj[3][3], adj_mag[3][3];
    for (int i = 0; i < 3; ++i) {
        int r1 = (i == 0) ? 1 : 0;
        int r2 = (i == 2) ? 1 : 2;
        for (int j = 0; j < 3; ++j) {
            int c1 = (j == 0) ? 1 : 0;
            int c2i = (j == 2) ? 1 : 2;
            double p1 = S[r1 * 3 + c1] * S[r2 * 3 + c2i];
            double p2 = S[r1 * 3 + c2i] * S[r2 * 3 + c1];
            double cof = p1 - p2;
            if (((i + j) & 1) != 0) cof = -cof;
            adj[j][i] = cof;
            adj_mag[j][i] = fabs(p1) + fabs(p2);
        }
    }
    double det = S[0] * adj[0][0] + S[1] * adj[0][1] + S[2] * adj[0][2];
    double det_mag = fabs(S[0]) * adj_mag[0][0] +
                     fabs(S[1]) * adj_mag[0][1] +
                     fabs(S[2]) * adj_mag[0][2];
    if (!isfinite(det) || !isfinite(det_mag) || det <= 32.0 * UNIT_ROUNDOFF * det_mag) {
        return TIER1_ESCALATE;
    }

    /* Power-basis coefficients p[0..4] and rigorous error bounds p_err[0..4] */
    double vec[3][3];
    for (int i = 0; i < 3; ++i) {
        vec[0][i] = r0[i];
        vec[1][i] = v0[i];
        vec[2][i] = c2[i];
    }
    double p[5] = {0.0, 0.0, 0.0, 0.0, 0.0};
    double pmag[5] = {0.0, 0.0, 0.0, 0.0, 0.0};
    for (int a = 0; a < 3; ++a) {
        for (int b = 0; b < 3; ++b) {
            int k = a + b;
            for (int i = 0; i < 3; ++i) {
                for (int j = 0; j < 3; ++j) {
                    p[k] += vec[a][i] * adj[i][j] * vec[b][j];
                    pmag[k] += fabs(vec[a][i]) * adj_mag[i][j] * fabs(vec[b][j]);
                }
            }
        }
    }
    p[0] -= tau2 * det;
    pmag[0] += fabs(tau2) * det_mag;

    double p_err[5];
    int deg = 0;
    for (int k = 0; k < 5; ++k) {
        if (!isfinite(p[k]) || !isfinite(pmag[k]) || pmag[k] > 1e220) {
            return TIER1_ESCALATE;
        }
        p_err[k] = 128.0 * UNIT_ROUNDOFF * pmag[k];
        if (p[k] != 0.0 || p_err[k] > 0.0) {
            deg = k;
        }
    }
    if (deg == 0) {
        if (p[0] > p_err[0]) return VERDICT_SAFE_CONTINUOUS_WINDOW;
        if (p[0] < -p_err[0]) return VERDICT_UNSAFE_BREACH;
        return TIER1_ESCALATE;
    }

    /* 1. Certified negative witness at 9 evenly spaced sample points in [t0, t1] */
    double h_full = t1 - t0;
    for (int s = 0; s <= 8; ++s) {
        double ts = t0 + h_full * ((double)s * 0.125);
        double tpow = 1.0;
        double at = fabs(ts);
        double val = 0.0;
        double err = 0.0;
        for (int k = 0; k <= deg; ++k) {
            val += p[k] * tpow;
            err += (p_err[k] + 64.0 * UNIT_ROUNDOFF * fabs(p[k])) * fabs(tpow);
            tpow *= ts;
            (void)at;
        }
        if (isfinite(val) && isfinite(err) && val < -2.0 * err && err > 0.0) {
            /* Note: ts might have 1-ULP rounding if h_full*s/8 isn't exact; restrict to exact endpoints/dyadics */
            double t_lo = t0 + h_full * ((double)s * 0.125);
            if (t_lo >= t0 && t_lo <= t1) {
                /* Add Lipschitz bound for <= 2 ULP error in ts itself */
                double deriv_mag = 0.0;
                double ap = 1.0;
                for (int k = 1; k <= deg; ++k) {
                    deriv_mag += (double)k * (fabs(p[k]) + p_err[k]) * ap;
                    ap *= (fabs(t_lo) + 1.0);
                }
                double t_err = 4.0 * UNIT_ROUNDOFF * (fabs(t0) + fabs(t1) + 1.0);
                double tot_err = 2.0 * err + deriv_mag * t_err;
                if (isfinite(tot_err) && val < -tot_err) {
                    return VERDICT_UNSAFE_BREACH;
                }
            }
        }
    }

    /* 2. Certified positive enclosure over 4 subintervals via Bernstein basis */
    const int n_sub = 4;
    double step = h_full * 0.25;
    if (!isfinite(step) || step <= 0.0) {
        return TIER1_ESCALATE;
    }
    int all_safe = 1;
    for (int sub = 0; sub < n_sub; ++sub) {
        double a = t0 + (double)sub * step;
        double b_end = (sub == n_sub - 1) ? t1 : (t0 + (double)(sub + 1) * step);
        double h = b_end - a;
        if (!(h > 0.0)) {
            all_safe = 0;
            break;
        }
        /* Shift P(a + h*u) = sum_{m=0}^deg g[m] u^m */
        double g[5] = {0.0, 0.0, 0.0, 0.0, 0.0};
        double g_err[5] = {0.0, 0.0, 0.0, 0.0, 0.0};
        double a_pow[5], h_pow[5], aa_pow[5];
        a_pow[0] = 1.0; h_pow[0] = 1.0; aa_pow[0] = 1.0;
        for (int k = 1; k <= deg; ++k) {
            a_pow[k] = a_pow[k - 1] * a;
            aa_pow[k] = aa_pow[k - 1] * fabs(a);
            h_pow[k] = h_pow[k - 1] * h;
        }
        for (int m = 0; m <= deg; ++m) {
            for (int k = m; k <= deg; ++k) {
                double ckm = comb_d(k, m);
                double term = p[k] * ckm * a_pow[k - m] * h_pow[m];
                double mag = (fabs(p[k]) + p_err[k]) * ckm * aa_pow[k - m] * h_pow[m];
                g[m] += term;
                g_err[m] += p_err[k] * ckm * aa_pow[k - m] * h_pow[m] + 128.0 * UNIT_ROUNDOFF * mag;
            }
        }
        /* Convert g[0..deg] to Bernstein coefficients b[0..deg] on [0, 1] */
        for (int i = 0; i <= deg; ++i) {
            double bi_val = 0.0;
            double bi_err = 0.0;
            for (int m = 0; m <= i; ++m) {
                double ratio = comb_d(i, m) / comb_d(deg, m);
                bi_val += ratio * g[m];
                bi_err += ratio * (g_err[m] + 128.0 * UNIT_ROUNDOFF * fabs(g[m]));
            }
            if (!isfinite(bi_val) || !isfinite(bi_err) || !(bi_val > 2.0 * bi_err)) {
                all_safe = 0;
                break;
            }
        }
        if (!all_safe) {
            break;
        }
    }
    if (all_safe) {
        return VERDICT_SAFE_CONTINUOUS_WINDOW;
    }
    return TIER1_ESCALATE;
}

/* ========================================================================= */
/* Parsing Helpers                                                           */
/* ========================================================================= */

static int read_nonempty_line(FILE *fp, char *buf, size_t cap) {
    while (fgets(buf, (int)cap, fp) != NULL) {
        size_t len = strlen(buf);
        while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r')) {
            buf[--len] = '\0';
        }
        if (len == 0 || buf[0] == '#') {
            continue;
        }
        return 1;
    }
    return 0;
}

static char *next_tok(char **p) {
    char *s = *p;
    while (*s == ' ' || *s == '\t') s++;
    if (*s == '\0') return NULL;
    char *start = s;
    while (*s != '\0' && *s != ' ' && *s != '\t') s++;
    if (*s != '\0') {
        *s = '\0';
        s++;
    }
    *p = s;
    return start;
}

static int parse_int_strict(const char *tok, int *out) {
    if (tok == NULL || *tok == '\0') return 0;
    char *end = NULL;
    long v = strtol(tok, &end, 10);
    if (end == tok || *end != '\0') return 0;
    *out = (int)v;
    return 1;
}

static void parse_griddef(FILE *fp, char *hdr_rest) {
    if (g_num_grids >= MAX_GRIDS) {
        t2_fail("Exceeded MAX_GRIDS");
    }
    GridDef *gd = &g_grids[g_num_grids++];
    memset(gd, 0, sizeof(*gd));

    char *gid = next_tok(&hdr_rest);
    char *t_nb = next_tok(&hdr_rest);
    char *t_ne = next_tok(&hdr_rest);
    char *t_tu = next_tok(&hdr_rest);
    char *t_tv = next_tok(&hdr_rest);
    if (!gid || !t_nb || !t_ne || !t_tu || !t_tv) {
        t2_fail("Malformed GRIDDEF header");
    }
    copy_token_strict(gd->id, sizeof(gd->id), gid, "GRIDDEF id length out of bounds");
    if (!parse_int_strict(t_nb, &gd->n_bus) ||
        !parse_int_strict(t_ne, &gd->n_base_edges) ||
        !parse_int_strict(t_tu, &gd->target_u) ||
        !parse_int_strict(t_tv, &gd->target_v)) {
        t2_fail_case(gd->id, "Malformed GRIDDEF integers");
    }
    if (gd->n_bus < 2 || gd->n_bus > T2_MAX_BUS ||
        gd->n_base_edges < gd->n_bus - 1 || gd->n_base_edges >= T2_MAX_EDGES) {
        t2_fail_case(gd->id, "GRIDDEF dimensions out of bounds");
    }

    /* PARENTS line */
    if (!read_nonempty_line(fp, g_line, sizeof(g_line))) {
        t2_fail_case(gd->id, "Missing PARENTS line");
    }
    char *p = g_line;
    char *kw = next_tok(&p);
    if (!kw || strcmp(kw, "PARENTS") != 0) {
        t2_fail_case(gd->id, "Expected PARENTS keyword");
    }
    for (int i = 0; i < gd->n_bus; ++i) {
        char *tk = next_tok(&p);
        if (!parse_int_strict(tk, &gd->parents[i])) {
            t2_fail_case(gd->id, "Malformed PARENTS entry");
        }
    }

    /* EDGES line */
    if (!read_nonempty_line(fp, g_line, sizeof(g_line))) {
        t2_fail_case(gd->id, "Missing EDGES line");
    }
    p = g_line;
    kw = next_tok(&p);
    if (!kw || strcmp(kw, "EDGES") != 0) {
        t2_fail_case(gd->id, "Expected EDGES keyword");
    }
    int n_red = gd->n_bus - 1;
    for (int i = 0; i < n_red; ++i) {
        for (int j = 0; j < n_red; ++j) {
            gd->base_mat[i][j] = 0.0;
        }
    }
    for (int e = 0; e < gd->n_base_edges; ++e) {
        char *tu = next_tok(&p);
        char *tv = next_tok(&p);
        char *tw = next_tok(&p);
        if (!parse_int_strict(tu, &gd->base_edges[e].u) ||
            !parse_int_strict(tv, &gd->base_edges[e].v) ||
            !tw || !rat_parse(&gd->base_edges[e].w, tw)) {
            t2_fail_case(gd->id, "Malformed EDGES entry");
        }
        double wf = rat_to_exact_double(&gd->base_edges[e].w, gd->id);
        int u = gd->base_edges[e].u;
        int v = gd->base_edges[e].v;
        if (u > 0) gd->base_mat[u - 1][u - 1] += wf;
        if (v > 0) gd->base_mat[v - 1][v - 1] += wf;
        if (u > 0 && v > 0) {
            gd->base_mat[u - 1][v - 1] -= wf;
            gd->base_mat[v - 1][u - 1] -= wf;
        }
    }

    /* XSOL line */
    if (!read_nonempty_line(fp, g_line, sizeof(g_line))) {
        t2_fail_case(gd->id, "Missing XSOL line");
    }
    p = g_line;
    kw = next_tok(&p);
    if (!kw || strcmp(kw, "XSOL") != 0) {
        t2_fail_case(gd->id, "Expected XSOL keyword");
    }
    for (int i = 0; i < gd->n_bus; ++i) {
        char *tx = next_tok(&p);
        if (!tx || !rat_parse(&gd->x_sol[i], tx)) {
            t2_fail_case(gd->id, "Malformed XSOL entry");
        }
    }

    /* Immediately certify base grid H0 is SPD and H0 * x_sol == e_u - e_v */
    Rat zero_w;
    rat_zero(&zero_w);
    if (t2_kron_corridor_certify(gd->n_bus, gd->n_base_edges, gd->base_edges,
                                 gd->parents, gd->target_u, gd->target_v,
                                 &zero_w, gd->x_sol) != VERDICT_SAFE_SPD) {
        t2_fail_case(gd->id, "GRIDDEF base H0 / XSOL certification failed");
    }
    rat_sub(&gd->r_eff, &gd->x_sol[gd->target_u], &gd->x_sol[gd->target_v]);
    if (gd->r_eff.num.sign <= 0) {
        t2_fail_case(gd->id, "GRIDDEF non-positive R_eff");
    }
}

/* ========================================================================= */
/* Main Manifest Processor                                                   */
/* ========================================================================= */

static void process_manifest(const char *path, int collect_s5, RunStats *st) {
    FILE *fp = fopen(path, "r");
    if (fp == NULL) {
        t2_fail("Cannot open manifest file");
    }
    g_num_grids = 0;
    g_s5_count = 0;
    memset(st, 0, sizeof(*st));

    Sha256Ctx sha;
    t2_sha256_init(&sha);

    if (!read_nonempty_line(fp, g_line, sizeof(g_line))) {
        fclose(fp);
        t2_fail("Empty manifest file");
    }
    char *p = g_line;
    char *magic = next_tok(&p);
    char *t_expected_total = next_tok(&p);
    int expected_total = 0;
    if (!magic || strcmp(magic, "W2_ATLAS_V1") != 0 || !parse_int_strict(t_expected_total, &expected_total)) {
        fclose(fp);
        t2_fail("Invalid W2_ATLAS_V1 manifest header");
    }

    while (read_nonempty_line(fp, g_line, sizeof(g_line))) {
        p = g_line;
        char *rec = next_tok(&p);
        if (!rec) continue;
        if (strcmp(rec, "GRIDDEF") == 0) {
            parse_griddef(fp, p);
            continue;
        }
        if (strcmp(rec, "CASE") != 0) {
            fclose(fp);
            t2_fail("Unexpected record keyword in manifest");
        }
        char *cid_tok = next_tok(&p);
        char *suite_tok = next_tok(&p);
        char *kind_tok = next_tok(&p);
        if (!cid_tok || !suite_tok || !kind_tok) {
            fclose(fp);
            t2_fail("Malformed CASE header");
        }
        char cid[64], suite[64], kind[32];
        copy_token_strict(cid, sizeof(cid), cid_tok, "CASE id length out of bounds");
        copy_token_strict(suite, sizeof(suite), suite_tok, "CASE suite length out of bounds");
        copy_token_strict(kind, sizeof(kind), kind_tok, "CASE kind length out of bounds");

        int exact_verdict = 0;
        int guard_verdict = 0;
        int escalated = 0;
        int expected_verdict = 0;

        if (strcmp(kind, "SYM") == 0) {
            int n = 0, exp_p = 0, exp_z = 0, exp_neg = 0;
            char *tn = next_tok(&p);
            char *tv = next_tok(&p);
            char *tep = next_tok(&p);
            char *tez = next_tok(&p);
            char *ten = next_tok(&p);
            if (!parse_int_strict(tn, &n) || !tv ||
                !parse_int_strict(tep, &exp_p) ||
                !parse_int_strict(tez, &exp_z) ||
                !parse_int_strict(ten, &exp_neg)) {
                fclose(fp);
                t2_fail_case(cid, "Malformed SYM header");
            }
            expected_verdict = parse_verdict_name(tv);
            if (n <= 0 || n > T2_MAX_DENSE_N || expected_verdict == 0) {
                fclose(fp);
                t2_fail_case(cid, "Invalid SYM dimension or expected verdict");
            }
            if (!read_nonempty_line(fp, g_line, sizeof(g_line))) {
                fclose(fp);
                t2_fail_case(cid, "Missing MAT line");
            }
            char *mp = g_line;
            char *mkw = next_tok(&mp);
            if (!mkw || strcmp(mkw, "MAT") != 0) {
                fclose(fp);
                t2_fail_case(cid, "Expected MAT keyword");
            }
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j <= i; ++j) {
                    char *tok = next_tok(&mp);
                    if (!tok || !rat_parse(&g_dense_A[i][j], tok)) {
                        fclose(fp);
                        t2_fail_case(cid, "Malformed MAT rational entry");
                    }
                    double df = rat_to_exact_double(&g_dense_A[i][j], cid);
                    g_f64_mat[i][j] = df;
                    if (i != j) {
                        g_dense_A[j][i] = g_dense_A[i][j];
                        g_f64_mat[j][i] = df;
                    }
                }
            }
            /* Tier-2 Exact verification (dual-oracle cross-check for n <= 5) */
            Inertia in_ldlt;
            if (!t2_sym_inertia_ldlt(n, &g_dense_A[0][0], T2_MAX_DENSE_N, &in_ldlt)) {
                fclose(fp);
                t2_fail_case(cid, "Tier-2 LDL^T failed");
            }
            if (n <= 5) {
                Inertia in_sturm;
                if (!t2_sym_inertia_sturm(n, &g_dense_A[0][0], T2_MAX_DENSE_N, &in_sturm)) {
                    fclose(fp);
                    t2_fail_case(cid, "Tier-2 Sturm inertia failed");
                }
                if (in_ldlt.n_pos != in_sturm.n_pos ||
                    in_ldlt.n_zero != in_sturm.n_zero ||
                    in_ldlt.n_neg != in_sturm.n_neg) {
                    fclose(fp);
                    t2_fail_case(cid, "Tier-2 LDL^T vs Sturm inertia disagreement");
                }
            }
            if (in_ldlt.n_pos != exp_p || in_ldlt.n_zero != exp_z || in_ldlt.n_neg != exp_neg) {
                fclose(fp);
                t2_fail_case(cid, "Exact inertia mismatch vs expected");
            }
            if (in_ldlt.n_neg > 0) exact_verdict = VERDICT_UNSAFE_UNSTABLE;
            else if (in_ldlt.n_zero > 0) exact_verdict = VERDICT_SINGULAR_BOUNDARY;
            else exact_verdict = VERDICT_SAFE_SPD;

            /* Adaptive Two-Tier Guard */
            int t1 = tier1_guard_sym_f64(n, &g_f64_mat[0][0], T2_MAX_BUS);
            if (t1 == TIER1_ESCALATE) {
                escalated = 1;
                guard_verdict = exact_verdict;
            } else {
                guard_verdict = t1;
            }

            /* Record Wilkinson-tube bin stats if suite is S1_TUBE (id format S1_TUBE_B<00..11>_...) */
            if (strcmp(suite, "S1_TUBE") == 0) {
                const char *bp = strstr(cid, "_B");
                if (bp != NULL && bp[2] >= '0' && bp[2] <= '9' && bp[3] >= '0' && bp[3] <= '9') {
                    int bidx = (bp[2] - '0') * 10 + (bp[3] - '0');
                    if (bidx >= 0 && bidx < 12) {
                        st->tube_bin_total[bidx]++;
                        if (escalated) st->tube_bin_esc[bidx]++;
                    }
                }
            }
        } else if (strcmp(kind, "KRON") == 0) {
            char *tgid = next_tok(&p);
            char *tv = next_tok(&p);
            char *tw = next_tok(&p);
            if (!tgid || !tv || !tw) {
                fclose(fp);
                t2_fail_case(cid, "Malformed KRON header");
            }
            int gidx = find_grid(tgid);
            expected_verdict = parse_verdict_name(tv);
            if (gidx < 0 || expected_verdict == 0) {
                fclose(fp);
                t2_fail_case(cid, "Unknown GRIDDEF or verdict in KRON");
            }
            Rat w_edge;
            if (!rat_parse(&w_edge, tw)) {
                fclose(fp);
                t2_fail_case(cid, "Malformed w_edge in KRON");
            }
            double wf = rat_to_exact_double(&w_edge, cid);
            GridDef *gd = &g_grids[gidx];

            /* Tier-2 Exact Rank-1 Kron verification */
            exact_verdict = t2_kron_corridor_certify(gd->n_bus, gd->n_base_edges,
                                                     gd->base_edges, gd->parents,
                                                     gd->target_u, gd->target_v,
                                                     &w_edge, gd->x_sol);
            if (exact_verdict == 0) {
                fclose(fp);
                t2_fail_case(cid, "Tier-2 Kron certification failed");
            }

            /* Build exact binary64 dense matrix H(w) = H0 + w * b*b^T for Tier-1 */
            int n_red = gd->n_bus - 1;
            for (int i = 0; i < n_red; ++i) {
                for (int j = 0; j < n_red; ++j) {
                    g_f64_mat[i][j] = gd->base_mat[i][j];
                }
            }
            int u = gd->target_u;
            int v = gd->target_v;
            if (u > 0) g_f64_mat[u - 1][u - 1] += wf;
            if (v > 0) g_f64_mat[v - 1][v - 1] += wf;
            if (u > 0 && v > 0) {
                g_f64_mat[u - 1][v - 1] -= wf;
                g_f64_mat[v - 1][u - 1] -= wf;
            }
            /* Verify modified entries in H(w) remain exact binary64 (zero-rounding matrix) */
            Rat diag_u, diag_v, off_uv;
            rat_zero(&diag_u); rat_zero(&diag_v); rat_zero(&off_uv);
            for (int e = 0; e < gd->n_base_edges; ++e) {
                int eu = gd->base_edges[e].u, ev = gd->base_edges[e].v;
                if (u > 0 && (eu == u || ev == u)) rat_add(&diag_u, &diag_u, &gd->base_edges[e].w);
                if (v > 0 && (eu == v || ev == v)) rat_add(&diag_v, &diag_v, &gd->base_edges[e].w);
                if ((eu == u && ev == v) || (eu == v && ev == u)) rat_sub(&off_uv, &off_uv, &gd->base_edges[e].w);
            }
            if (u > 0) {
                rat_add(&diag_u, &diag_u, &w_edge);
                (void)rat_to_exact_double(&diag_u, cid);
            }
            if (v > 0) {
                rat_add(&diag_v, &diag_v, &w_edge);
                (void)rat_to_exact_double(&diag_v, cid);
            }
            if (u > 0 && v > 0) {
                rat_sub(&off_uv, &off_uv, &w_edge);
                (void)rat_to_exact_double(&off_uv, cid);
            }

            /* Adaptive Two-Tier Guard */
            int t1 = tier1_guard_sym_f64(n_red, &g_f64_mat[0][0], T2_MAX_BUS);
            if (t1 == TIER1_ESCALATE) {
                escalated = 1;
                guard_verdict = exact_verdict;
            } else {
                guard_verdict = t1;
            }

            /* Optionally store for Suite S5 operational latency benchmark */
            if (collect_s5 && strcmp(suite, "S5_LATENCY") == 0) {
                if (g_s5_count >= MAX_S5_MATS || n_red > S5_MAX_DIM) {
                    fclose(fp);
                    t2_fail("Exceeded MAX_S5_MATS or S5_MAX_DIM");
                }
                S5BenchItem *it = &g_s5_items[g_s5_count++];
                it->grid_idx = gidx;
                it->n_red = n_red;
                it->w_edge_f64 = wf;
                memcpy(&it->w_edge_bits, &wf, sizeof(uint64_t));
                it->expected_verdict = exact_verdict;
                for (int i = 0; i < n_red; ++i) {
                    for (int j = 0; j < n_red; ++j) {
                        it->mat[i][j] = g_f64_mat[i][j];
                    }
                }
            }
        } else if (strcmp(kind, "DCMAT") == 0) {
            char *tgid = next_tok(&p);
            char *tv = next_tok(&p);
            char *tw = next_tok(&p);
            if (!tgid || !tv || !tw) {
                fclose(fp);
                t2_fail_case(cid, "Malformed DCMAT header");
            }
            int gidx = find_grid(tgid);
            expected_verdict = parse_verdict_name(tv);
            if (gidx < 0 || expected_verdict == 0) {
                fclose(fp);
                t2_fail_case(cid, "Unknown GRIDDEF or verdict in DCMAT");
            }
            Rat w_pos;
            if (!rat_parse(&w_pos, tw) || w_pos.num.sign <= 0) {
                fclose(fp);
                t2_fail_case(cid, "Malformed or non-positive w_pos in DCMAT");
            }
            double wf = rat_to_exact_double(&w_pos, cid);
            GridDef *gd = &g_grids[gidx];

            for (int e = 0; e < gd->n_base_edges; ++e) {
                g_dc_edges[e] = gd->base_edges[e];
            }
            g_dc_edges[gd->n_base_edges].u = gd->target_u;
            g_dc_edges[gd->n_base_edges].v = gd->target_v;
            g_dc_edges[gd->n_base_edges].w = w_pos;
            exact_verdict = t2_dc_mmatrix_certify(gd->n_bus, gd->n_base_edges + 1,
                                                  g_dc_edges, gd->parents);
            if (exact_verdict != VERDICT_SAFE_SPD) {
                fclose(fp);
                t2_fail_case(cid, "Tier-2 DC M-matrix certification failed");
            }

            int n_red = gd->n_bus - 1;
            for (int i = 0; i < n_red; ++i) {
                for (int j = 0; j < n_red; ++j) {
                    g_f64_mat[i][j] = gd->base_mat[i][j];
                }
            }
            int u = gd->target_u, v = gd->target_v;
            if (u > 0) g_f64_mat[u - 1][u - 1] += wf;
            if (v > 0) g_f64_mat[v - 1][v - 1] += wf;
            if (u > 0 && v > 0) {
                g_f64_mat[u - 1][v - 1] -= wf;
                g_f64_mat[v - 1][u - 1] -= wf;
            }
            int t1 = tier1_guard_sym_f64(n_red, &g_f64_mat[0][0], T2_MAX_BUS);
            if (t1 == TIER1_ESCALATE) {
                escalated = 1;
                guard_verdict = exact_verdict;
            } else {
                guard_verdict = t1;
            }
        } else if (strcmp(kind, "ACPF2") == 0) {
            char *tv = next_tok(&p);
            if (!tv) {
                fclose(fp);
                t2_fail_case(cid, "Malformed ACPF2 header");
            }
            expected_verdict = parse_verdict_name(tv);
            if (expected_verdict == 0) {
                fclose(fp);
                t2_fail_case(cid, "Invalid verdict in ACPF2");
            }
            if (!read_nonempty_line(fp, g_line, sizeof(g_line))) {
                fclose(fp);
                t2_fail_case(cid, "Missing ACPF line");
            }
            char *ap = g_line;
            char *akw = next_tok(&ap);
            if (!akw || strcmp(akw, "ACPF") != 0) {
                fclose(fp);
                t2_fail_case(cid, "Expected ACPF keyword");
            }
            Rat v_sq, pl, ql, gl, bl;
            char *t0 = next_tok(&ap);
            char *t1 = next_tok(&ap);
            char *t2 = next_tok(&ap);
            char *t3 = next_tok(&ap);
            char *t4 = next_tok(&ap);
            if (!t0 || !t1 || !t2 || !t3 || !t4 ||
                !rat_parse(&v_sq, t0) || !rat_parse(&pl, t1) || !rat_parse(&ql, t2) ||
                !rat_parse(&gl, t3) || !rat_parse(&bl, t4)) {
                fclose(fp);
                t2_fail_case(cid, "Malformed ACPF rational values");
            }
            double fv = rat_to_exact_double(&v_sq, cid);
            double fp_l = rat_to_exact_double(&pl, cid);
            double fq_l = rat_to_exact_double(&ql, cid);
            double fg = rat_to_exact_double(&gl, cid);
            double fb = rat_to_exact_double(&bl, cid);

            exact_verdict = t2_acpf_2bus_certify(&v_sq, &pl, &ql, &gl, &bl);
            int t1_v = tier1_guard_acpf2_f64(fv, fp_l, fq_l, fg, fb);
            if (t1_v == TIER1_ESCALATE) {
                escalated = 1;
                guard_verdict = exact_verdict;
            } else {
                guard_verdict = t1_v;
            }
        } else if (strcmp(kind, "ORB") == 0) {
            char *treg = next_tok(&p);
            char *tdeg = next_tok(&p);
            char *tv = next_tok(&p);
            int deg_exp = 0;
            if (!treg || !parse_int_strict(tdeg, &deg_exp) || !tv) {
                fclose(fp);
                t2_fail_case(cid, "Malformed ORB header");
            }
            expected_verdict = parse_verdict_name(tv);
            if (expected_verdict == 0 || (deg_exp != 2 && deg_exp != 4)) {
                fclose(fp);
                t2_fail_case(cid, "Invalid ORB degree or verdict");
            }
            if (!read_nonempty_line(fp, g_line, sizeof(g_line))) {
                fclose(fp);
                t2_fail_case(cid, "Missing ORB_DATA line");
            }
            char *op = g_line;
            char *okw = next_tok(&op);
            if (!okw || strcmp(okw, "ORB_DATA") != 0) {
                fclose(fp);
                t2_fail_case(cid, "Expected ORB_DATA keyword");
            }
            Rat vals[21];
            double fvals[21];
            for (int k = 0; k < 21; ++k) {
                char *tk = next_tok(&op);
                if (!tk || !rat_parse(&vals[k], tk)) {
                    fclose(fp);
                    t2_fail_case(cid, "Malformed ORB_DATA rational");
                }
                fvals[k] = rat_to_exact_double(&vals[k], cid);
            }
            /* Verify ECI satellite A initial position (eci + r0) is ALSO exact binary64 */
            for (int k = 0; k < 3; ++k) {
                Rat ra0;
                rat_add(&ra0, &vals[3 + k], &vals[6 + k]);
                (void)rat_to_exact_double(&ra0, cid);
            }
            Rat r0[3], v0[3], c2[3], S_rat[3][3];
            double fr0[3], fv0[3], fc2[3], fS[3][3];
            for (int k = 0; k < 3; ++k) {
                r0[k] = vals[6 + k];  fr0[k] = fvals[6 + k];
                v0[k] = vals[9 + k];  fv0[k] = fvals[9 + k];
                c2[k] = vals[12 + k]; fc2[k] = fvals[12 + k];
            }
            S_rat[0][0] = vals[15]; S_rat[0][1] = vals[16]; S_rat[0][2] = vals[17];
            S_rat[1][0] = vals[16]; S_rat[1][1] = vals[18]; S_rat[1][2] = vals[19];
            S_rat[2][0] = vals[17]; S_rat[2][1] = vals[19]; S_rat[2][2] = vals[20];
            fS[0][0] = fvals[15]; fS[0][1] = fvals[16]; fS[0][2] = fvals[17];
            fS[1][0] = fvals[16]; fS[1][1] = fvals[18]; fS[1][2] = fvals[19];
            fS[2][0] = fvals[17]; fS[2][1] = fvals[19]; fS[2][2] = fvals[20];

            exact_verdict = t2_orbital_certify_cov(r0, v0, c2, &S_rat[0][0], &vals[2], &vals[0], &vals[1]);
            if (exact_verdict == 0) {
                fclose(fp);
                t2_fail_case(cid, "Tier-2 orbital certification failed");
            }
            int t1_v = tier1_guard_orbital_f64(fvals[0], fvals[1], fvals[2], fr0, fv0, fc2, &fS[0][0]);
            if (t1_v == TIER1_ESCALATE) {
                escalated = 1;
                guard_verdict = exact_verdict;
            } else {
                guard_verdict = t1_v;
            }
        } else {
            fclose(fp);
            t2_fail_case(cid, "Unknown CASE kind");
        }

        /* Fail-closed checks: exact vs expected AND Adaptive Guard vs exact */
        if (exact_verdict != expected_verdict) {
            fclose(fp);
            t2_fail_case(cid, "Exact Tier-2 verdict disagrees with manifest expected verdict");
        }
        if (guard_verdict != exact_verdict) {
            fclose(fp);
            t2_fail_case(cid, "SOUNDNESS VIOLATION: Tier-1 Fast Guard disagreed with Tier-2 Exact");
        }

        /* Update streaming SHA-256 over canonical verdict line */
        char vrec[256];
        int vn = snprintf(vrec, sizeof(vrec), "%s|%s|%s|%s\n",
                          cid, suite, kind, verdict_name(exact_verdict));
        if (vn <= 0 || vn >= (int)sizeof(vrec)) {
            fclose(fp);
            t2_fail_case(cid, "Verdict record buffer overflow");
        }
        t2_sha256_update(&sha, (const uint8_t *)vrec, (size_t)vn);

        st->total_cases++;
        st->verdict_counts[exact_verdict]++;
        if (escalated) st->tier2_esc_total++;
        else st->tier1_fast_total++;

        SuiteStat *ss = get_or_add_suite(st, suite);
        ss->total++;
        if (escalated) ss->tier2_esc++;
        else ss->tier1_fast++;
    }

    fclose(fp);
    if (st->total_cases != expected_total) {
        t2_fail("Manifest case count mismatch vs W2_ATLAS_V1 header");
    }
    t2_sha256_final_hex(&sha, st->verdict_sha256);
}

/* ========================================================================= */
/* Output Formatters & Suite S5 Latency Benchmark                            */
/* ========================================================================= */

static int cmp_suite_stat(const void *a, const void *b) {
    const SuiteStat *sa = (const SuiteStat *)a;
    const SuiteStat *sb = (const SuiteStat *)b;
    return strcmp(sa->name, sb->name);
}

static void print_verify_json(const RunStats *st) {
    /* Sorted suite_counts and non-zero verdict_counts: byte-identical to Python */
    SuiteStat sorted[MAX_SUITES];
    for (int i = 0; i < st->n_suites; ++i) sorted[i] = st->suites[i];
    qsort(sorted, (size_t)st->n_suites, sizeof(SuiteStat), cmp_suite_stat);

    /* Canonical lexicographic order for verdict keys */
    static const int v_order[7] = {
        VERDICT_SAFE_CONTINUOUS_WINDOW,
        VERDICT_SAFE_PRE_NOSE,
        VERDICT_SAFE_SPD,
        VERDICT_SINGULAR_BOUNDARY,
        VERDICT_UNSAFE_BREACH,
        VERDICT_UNSAFE_PAST_NOSE,
        VERDICT_UNSAFE_UNSTABLE
    };

    printf("{\"cases_verified\": %d, \"suite_counts\": {", st->total_cases);
    for (int i = 0; i < st->n_suites; ++i) {
        if (i > 0) printf(", ");
        printf("\"%s\": %d", sorted[i].name, sorted[i].total);
    }
    printf("}, \"verdict_counts\": {");
    int first_v = 1;
    for (int i = 0; i < 7; ++i) {
        int code = v_order[i];
        if (st->verdict_counts[code] > 0) {
            if (!first_v) printf(", ");
            first_v = 0;
            printf("\"%s\": %d", verdict_name(code), st->verdict_counts[code]);
        }
    }
    printf("}, \"verdict_sha256\": \"%s\"}\n", st->verdict_sha256);
}

static void print_guard_report_json(const RunStats *st) {
    SuiteStat sorted[MAX_SUITES];
    for (int i = 0; i < st->n_suites; ++i) sorted[i] = st->suites[i];
    qsort(sorted, (size_t)st->n_suites, sizeof(SuiteStat), cmp_suite_stat);

    double esc_rate = (st->total_cases > 0)
                          ? ((double)st->tier2_esc_total / (double)st->total_cases)
                          : 0.0;

    printf("{\"total_cases\": %d, \"silent_flips\": %d, \"tier1_fast_certified\": %d, "
           "\"tier2_exact_escalated\": %d, \"escalation_rate\": %.6f, "
           "\"verdict_sha256\": \"%s\", \"suites\": {",
           st->total_cases, st->silent_flips, st->tier1_fast_total,
           st->tier2_esc_total, esc_rate, st->verdict_sha256);
    for (int i = 0; i < st->n_suites; ++i) {
        double sr = (sorted[i].total > 0)
                        ? ((double)sorted[i].tier2_esc / (double)sorted[i].total)
                        : 0.0;
        if (i > 0) printf(", ");
        printf("\"%s\": {\"total\": %d, \"tier1_fast\": %d, \"tier2_escalated\": %d, "
               "\"escalation_rate\": %.6f, \"silent_flips\": %d}",
               sorted[i].name, sorted[i].total, sorted[i].tier1_fast,
               sorted[i].tier2_esc, sr, sorted[i].flips);
    }
    printf("}, \"tube_bins\": [");
    for (int b = 0; b < 12; ++b) {
        double br = (st->tube_bin_total[b] > 0)
                        ? ((double)st->tube_bin_esc[b] / (double)st->tube_bin_total[b])
                        : 0.0;
        if (b > 0) printf(", ");
        printf("{\"bin\": %d, \"total\": %d, \"escalated\": %d, \"escalation_rate\": %.6f}",
               b, st->tube_bin_total[b], st->tube_bin_esc[b], br);
    }
    printf("]}\n");
}

static uint64_t now_ns_c11(void) {
    struct timespec ts;
    timespec_get(&ts, TIME_UTC);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int tier2_fast_kron_from_bits(const GridDef *gd, uint64_t w_bits) {
    Rat w_rat;
    if (!t2_bin64_bits_to_rat(w_bits, &w_rat)) {
        return 0;
    }
    /* Exact sign of 1 + (wn/wd)*(rn/rd) == sign(wd*rd + wn*rn) since wd > 0, rd > 0 (zero GCD!) */
    BigInt lhs, rhs, tot;
    bi_mul(&lhs, &w_rat.den, &gd->r_eff.den);
    bi_mul(&rhs, &w_rat.num, &gd->r_eff.num);
    bi_add(&tot, &lhs, &rhs);
    if (tot.sign > 0) return VERDICT_SAFE_SPD;
    if (tot.sign < 0) return VERDICT_UNSAFE_UNSTABLE;
    return VERDICT_SINGULAR_BOUNDARY;
}

static void run_bench_latency(const char *path, int reps) {
    RunStats st;
    process_manifest(path, 1, &st);
    if (g_s5_count <= 0) {
        t2_fail("No S5_LATENCY cases found in manifest");
    }
    if (reps < 1) reps = 1;

    /* Warmup */
    int warm = 0;
    for (int i = 0; i < g_s5_count; ++i) {
        warm += raw_unguarded_chol_f64(g_s5_items[i].n_red, &g_s5_items[i].mat[0][0], S5_MAX_DIM);
    }
    g_bench_sink = warm;

    /* 1. Raw Unguarded Float64 Cholesky */
    int raw_flips = 0;
    uint64_t t0 = now_ns_c11();
    int acc_raw = 0;
    for (int r = 0; r < reps; ++r) {
        for (int i = 0; i < g_s5_count; ++i) {
            int v = raw_unguarded_chol_f64(g_s5_items[i].n_red, &g_s5_items[i].mat[0][0], S5_MAX_DIM);
            acc_raw += v;
            if (r == 0 && v != g_s5_items[i].expected_verdict) {
                raw_flips++;
            }
        }
    }
    uint64_t t1 = now_ns_c11();
    g_bench_sink ^= acc_raw;

    /* 2. Adaptive Two-Tier Guard (Pre-certified H0 + Bit-Unpacked Exact Tier-2 Escalation) */
    int guard_flips = 0;
    int guard_esc = 0;
    uint64_t t2 = now_ns_c11();
    int acc_guard = 0;
    for (int r = 0; r < reps; ++r) {
        for (int i = 0; i < g_s5_count; ++i) {
            int v = tier1_guard_sym_f64(g_s5_items[i].n_red, &g_s5_items[i].mat[0][0], S5_MAX_DIM);
            if (v == TIER1_ESCALATE) {
                if (r == 0) guard_esc++;
                v = tier2_fast_kron_from_bits(&g_grids[g_s5_items[i].grid_idx],
                                              g_s5_items[i].w_edge_bits);
            }
            acc_guard += v;
            if (r == 0 && v != g_s5_items[i].expected_verdict) {
                guard_flips++;
            }
        }
    }
    uint64_t t3 = now_ns_c11();
    g_bench_sink ^= acc_guard;

    /* 3. Adaptive Two-Tier Guard (Full Uncached Graph + H0*x=b Re-Verification on Escalation) */
    int full_flips = 0;
    uint64_t t4 = now_ns_c11();
    int acc_full = 0;
    for (int r = 0; r < reps; ++r) {
        for (int i = 0; i < g_s5_count; ++i) {
            int v = tier1_guard_sym_f64(g_s5_items[i].n_red, &g_s5_items[i].mat[0][0], S5_MAX_DIM);
            if (v == TIER1_ESCALATE) {
                Rat w_rat;
                const GridDef *gd = &g_grids[g_s5_items[i].grid_idx];
                if (!t2_bin64_bits_to_rat(g_s5_items[i].w_edge_bits, &w_rat)) {
                    t2_fail("Bit unpack failed in benchmark");
                }
                v = t2_kron_corridor_certify(gd->n_bus, gd->n_base_edges,
                                             gd->base_edges, gd->parents,
                                             gd->target_u, gd->target_v,
                                             &w_rat, gd->x_sol);
            }
            acc_full += v;
            if (r == 0 && v != g_s5_items[i].expected_verdict) {
                full_flips++;
            }
        }
    }
    uint64_t t5 = now_ns_c11();
    g_bench_sink ^= acc_full;

    if (guard_flips != 0 || full_flips != 0) {
        t2_fail("SOUNDNESS VIOLATION in S5 latency benchmark");
    }

    double total_evals = (double)reps * (double)g_s5_count;
    double ns_raw = (double)(t1 - t0) / total_evals;
    double ns_guard = (double)(t3 - t2) / total_evals;
    double ns_full = (double)(t5 - t4) / total_evals;
    double ovh_guard_pct = (ns_raw > 0.0) ? ((ns_guard - ns_raw) / ns_raw * 100.0) : 0.0;
    double ovh_full_pct = (ns_raw > 0.0) ? ((ns_full - ns_raw) / ns_raw * 100.0) : 0.0;
    double esc_rate = (double)guard_esc / (double)g_s5_count;

    printf("{\"s5_cases\": %d, \"matrix_dim\": %d, \"reps\": %d, "
           "\"raw_chol_ns_per_mat\": %.2f, \"raw_chol_silent_flips\": %d, "
           "\"guard_ns_per_mat\": %.2f, \"guard_silent_flips\": %d, "
           "\"guard_escalated_cases\": %d, \"guard_escalation_rate\": %.6f, "
           "\"guard_overhead_pct\": %.3f, "
           "\"guard_full_reverify_ns_per_mat\": %.2f, \"guard_full_reverify_overhead_pct\": %.3f}\n",
           g_s5_count, g_s5_items[0].n_red, reps,
           ns_raw, raw_flips,
           ns_guard, guard_flips,
           guard_esc, esc_rate,
           ovh_guard_pct,
           ns_full, ovh_full_pct);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s [--verify|--guard-report|--bench-latency] <manifest> [reps]\n",
                argc > 0 ? argv[0] : "exact_cliff_guard");
        return 2;
    }
    if (strcmp(argv[1], "--verify") == 0) {
        RunStats st;
        process_manifest(argv[2], 0, &st);
        print_verify_json(&st);
        return 0;
    }
    if (strcmp(argv[1], "--guard-report") == 0) {
        RunStats st;
        process_manifest(argv[2], 0, &st);
        print_guard_report_json(&st);
        return 0;
    }
    if (strcmp(argv[1], "--bench-latency") == 0) {
        int reps = 30;
        if (argc >= 4) {
            if (!parse_int_strict(argv[3], &reps) || reps < 1 || reps > 1000) {
                t2_fail("Invalid reps for --bench-latency");
            }
        }
        run_bench_latency(argv[2], reps);
        return 0;
    }
    fprintf(stderr, "Unknown option: %s\n", argv[1]);
    return 2;
}
