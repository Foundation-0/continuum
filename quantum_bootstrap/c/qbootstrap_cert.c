/*
 * qbootstrap_cert.c — Zero-Float Arbitrary-Precision ISO C11 Quantum Bootstrap Verifier
 *
 * Independent, zero-shared-code exact rational (BigInt / BigRat) verifier for:
 *   1. Exact Heisenberg moment recursion for H = p^2 + mu*x^2 + g*x^4 (g != 0 and g = 0).
 *   2. Exact affine-in-m2 polynomial compilation m_{2s}(E, m_2) = A_s(E) + B_s(E)*m_2
 *      and centered Taylor-shift continuum upper bound Q_upper(B) over [E_lo, E_hi] x [m2_lo, m2_hi].
 *   3. Exact rational LDL^T positive-definiteness check for harmonic eigenstates and
 *      Wilkinson-tube exact feasible states.
 *   4. Fail-closed verification of harmonic null certificates, continuum box partitions
 *      (exact area conservation + containment + pairwise non-overlap + Q_upper < 0 +
 *      variational/virial global caps), and Wilkinson smoking-gun witnesses.
 *
 * Build (zero floats, zero -lm, zero external libraries):
 *   gcc -std=c11 -O2 -Wall -Wextra -Werror qbootstrap_cert.c -o qbootstrap_cert
 *   gcc -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined qbootstrap_cert.c -o qbootstrap_cert_asan
 */

#include <ctype.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * 1. Exact Arbitrary-Precision Signed Integer (BigInt, base 2^30 limbs)
 * ========================================================================= */

#define BI_BITS 30u
#define BI_BASE ((uint32_t)1u << BI_BITS)
#define BI_MASK (BI_BASE - 1u)

typedef struct {
    int sign;       /* 0 for zero, +1 for positive, -1 for negative */
    size_t len;     /* number of used limbs (0 iff sign == 0) */
    size_t cap;
    uint32_t *d;    /* little-endian limbs in [0, 2^30 - 1] */
} BigInt;

static void die_oom(void) {
    fprintf(stderr, "FATAL: out of memory\n");
    exit(2);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1u);
    if (!p) die_oom();
    return p;
}

static void *xcalloc(size_t count, size_t sz) {
    void *p = calloc(count ? count : 1u, sz ? sz : 1u);
    if (!p) die_oom();
    return p;
}

static void *xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n ? n : 1u);
    if (!p) die_oom();
    return p;
}

static void bi_init(BigInt *a) {
    a->sign = 0;
    a->len = 0;
    a->cap = 0;
    a->d = NULL;
}

static void bi_free(BigInt *a) {
    free(a->d);
    a->d = NULL;
    a->len = 0;
    a->cap = 0;
    a->sign = 0;
}

static void bi_reserve(BigInt *a, size_t need) {
    if (need > a->cap) {
        size_t ncap = a->cap ? a->cap : 4u;
        while (ncap < need) {
            if (ncap > SIZE_MAX / 2u) die_oom();
            ncap *= 2u;
        }
        a->d = (uint32_t *)xrealloc(a->d, ncap * sizeof(uint32_t));
        a->cap = ncap;
    }
}

static void bi_trim(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0u) {
        a->len--;
    }
    if (a->len == 0) {
        a->sign = 0;
    }
}

static void bi_zero(BigInt *a) {
    a->len = 0;
    a->sign = 0;
}

static void bi_set_i64(BigInt *a, int64_t v) {
    if (v == 0) {
        bi_zero(a);
        return;
    }
    uint64_t mag;
    if (v < 0) {
        a->sign = -1;
        mag = (uint64_t)(-(v + 1)) + 1u;
    } else {
        a->sign = 1;
        mag = (uint64_t)v;
    }
    bi_reserve(a, 3u);
    a->len = 0;
    while (mag > 0) {
        a->d[a->len++] = (uint32_t)(mag & BI_MASK);
        mag >>= BI_BITS;
    }
    bi_trim(a);
}

static void bi_copy(BigInt *dst, const BigInt *src) {
    if (dst == src) return;
    if (src->sign == 0) {
        bi_zero(dst);
        return;
    }
    bi_reserve(dst, src->len);
    memcpy(dst->d, src->d, src->len * sizeof(uint32_t));
    dst->len = src->len;
    dst->sign = src->sign;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (size_t i = a->len; i > 0; i--) {
        uint32_t da = a->d[i - 1];
        uint32_t db = b->d[i - 1];
        if (da != db) return (da < db) ? -1 : 1;
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = bi_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

static void bi_neg(BigInt *a) {
    if (a->sign != 0) a->sign = -a->sign;
}

static void bi_abs(BigInt *a) {
    if (a->sign < 0) a->sign = 1;
}

static void bi_add_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    size_t maxl = (a->len > b->len) ? a->len : b->len;
    bi_reserve(out, maxl + 1u);
    uint64_t carry = 0;
    for (size_t i = 0; i < maxl; i++) {
        uint64_t sum = carry;
        if (i < a->len) sum += a->d[i];
        if (i < b->len) sum += b->d[i];
        out->d[i] = (uint32_t)(sum & BI_MASK);
        carry = sum >> BI_BITS;
    }
    out->len = maxl;
    if (carry) {
        out->d[out->len++] = (uint32_t)carry;
    }
    out->sign = (out->len > 0) ? 1 : 0;
}

/* Requires |a| >= |b| */
static void bi_sub_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    bi_reserve(out, a->len);
    int64_t borrow = 0;
    for (size_t i = 0; i < a->len; i++) {
        int64_t diff = (int64_t)a->d[i] - borrow - ((i < b->len) ? (int64_t)b->d[i] : 0);
        if (diff < 0) {
            diff += (int64_t)BI_BASE;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out->d[i] = (uint32_t)diff;
    }
    out->len = a->len;
    out->sign = 1;
    bi_trim(out);
}

static void bi_add(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt tmp;
    bi_init(&tmp);
    if (a->sign == 0) {
        bi_copy(&tmp, b);
    } else if (b->sign == 0) {
        bi_copy(&tmp, a);
    } else if (a->sign == b->sign) {
        bi_add_abs(&tmp, a, b);
        if (tmp.sign != 0) tmp.sign = a->sign;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_zero(&tmp);
        } else if (c > 0) {
            bi_sub_abs(&tmp, a, b);
            if (tmp.sign != 0) tmp.sign = a->sign;
        } else {
            bi_sub_abs(&tmp, b, a);
            if (tmp.sign != 0) tmp.sign = b->sign;
        }
    }
    bi_copy(out, &tmp);
    bi_free(&tmp);
}

static void bi_mul_u32(BigInt *a, uint32_t m) {
    if (a->sign == 0 || m == 0u) {
        bi_zero(a);
        return;
    }
    if (m == 1u) return;
    bi_reserve(a, a->len + 2u);
    uint64_t carry = 0;
    for (size_t i = 0; i < a->len; i++) {
        uint64_t prod = (uint64_t)a->d[i] * (uint64_t)m + carry;
        a->d[i] = (uint32_t)(prod & BI_MASK);
        carry = prod >> BI_BITS;
    }
    while (carry > 0) {
        a->d[a->len++] = (uint32_t)(carry & BI_MASK);
        carry >>= BI_BITS;
    }
}

static void bi_add_u32_abs(BigInt *a, uint32_t v) {
    if (v == 0u) return;
    if (a->sign == 0) {
        bi_set_i64(a, (int64_t)v);
        return;
    }
    bi_reserve(a, a->len + 1u);
    uint64_t carry = v;
    for (size_t i = 0; i < a->len && carry > 0; i++) {
        uint64_t sum = (uint64_t)a->d[i] + carry;
        a->d[i] = (uint32_t)(sum & BI_MASK);
        carry = sum >> BI_BITS;
    }
    if (carry > 0) {
        a->d[a->len++] = (uint32_t)carry;
    }
}

static void bi_mul(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_zero(out);
        return;
    }
    size_t n = a->len + b->len;
    uint64_t *acc = (uint64_t *)xcalloc(n, sizeof(uint64_t));
    for (size_t i = 0; i < a->len; i++) {
        uint64_t ai = a->d[i];
        uint64_t carry = 0;
        for (size_t j = 0; j < b->len; j++) {
            uint64_t cur = acc[i + j] + ai * (uint64_t)b->d[j] + carry;
            acc[i + j] = cur & BI_MASK;
            carry = cur >> BI_BITS;
        }
        size_t k = i + b->len;
        while (carry > 0) {
            uint64_t cur = acc[k] + carry;
            acc[k] = cur & BI_MASK;
            carry = cur >> BI_BITS;
            k++;
        }
    }
    bi_reserve(out, n);
    for (size_t i = 0; i < n; i++) {
        out->d[i] = (uint32_t)acc[i];
    }
    free(acc);
    out->len = n;
    out->sign = a->sign * b->sign;
    bi_trim(out);
}

static size_t bi_bitlen(const BigInt *a) {
    if (a->sign == 0) return 0;
    uint32_t top = a->d[a->len - 1];
    size_t bits = (a->len - 1u) * BI_BITS;
    while (top > 0u) {
        bits++;
        top >>= 1u;
    }
    return bits;
}

static int bi_get_bit(const BigInt *a, size_t bit) {
    size_t limb = bit / BI_BITS;
    size_t off = bit % BI_BITS;
    if (limb >= a->len) return 0;
    return (int)((a->d[limb] >> off) & 1u);
}

static void bi_set_bit(BigInt *a, size_t bit) {
    size_t limb = bit / BI_BITS;
    size_t off = bit % BI_BITS;
    if (limb >= a->len) {
        bi_reserve(a, limb + 1u);
        for (size_t i = a->len; i <= limb; i++) a->d[i] = 0u;
        a->len = limb + 1u;
    }
    a->d[limb] |= ((uint32_t)1u << off);
    if (a->sign == 0) a->sign = 1;
}

static void bi_shl1(BigInt *a) {
    if (a->sign == 0) return;
    bi_reserve(a, a->len + 1u);
    uint32_t carry = 0;
    for (size_t i = 0; i < a->len; i++) {
        uint32_t next_carry = a->d[i] >> (BI_BITS - 1u);
        a->d[i] = ((a->d[i] << 1u) & BI_MASK) | carry;
        carry = next_carry;
    }
    if (carry) {
        a->d[a->len++] = carry;
    }
}

static void bi_shl_bits(BigInt *a, size_t k) {
    if (a->sign == 0 || k == 0) return;
    size_t limb_shift = k / BI_BITS;
    size_t bit_shift = k % BI_BITS;
    size_t new_len = a->len + limb_shift + 1u;
    bi_reserve(a, new_len);
    for (size_t i = a->len; i > 0; i--) {
        a->d[i - 1u + limb_shift] = a->d[i - 1u];
    }
    for (size_t i = 0; i < limb_shift; i++) a->d[i] = 0u;
    a->len += limb_shift;
    if (bit_shift > 0) {
        uint32_t carry = 0;
        for (size_t i = limb_shift; i < a->len; i++) {
            uint32_t next_carry = a->d[i] >> (BI_BITS - bit_shift);
            a->d[i] = ((a->d[i] << bit_shift) & BI_MASK) | carry;
            carry = next_carry;
        }
        if (carry) {
            a->d[a->len++] = carry;
        }
    }
    bi_trim(a);
}

static void bi_shr_bits(BigInt *a, size_t k) {
    if (a->sign == 0 || k == 0) return;
    size_t limb_shift = k / BI_BITS;
    size_t bit_shift = k % BI_BITS;
    if (limb_shift >= a->len) {
        bi_zero(a);
        return;
    }
    size_t rem_len = a->len - limb_shift;
    for (size_t i = 0; i < rem_len; i++) {
        a->d[i] = a->d[i + limb_shift];
    }
    a->len = rem_len;
    if (bit_shift > 0) {
        uint32_t carry = 0;
        for (size_t i = a->len; i > 0; i--) {
            uint32_t cur = a->d[i - 1u];
            a->d[i - 1u] = (cur >> bit_shift) | (carry << (BI_BITS - bit_shift));
            carry = cur & (((uint32_t)1u << bit_shift) - 1u);
        }
    }
    bi_trim(a);
}

static size_t bi_ctz(const BigInt *a) {
    if (a->sign == 0) return 0;
    size_t z = 0;
    for (size_t i = 0; i < a->len; i++) {
        if (a->d[i] == 0u) {
            z += BI_BITS;
        } else {
            uint32_t v = a->d[i];
            while ((v & 1u) == 0u) {
                z++;
                v >>= 1u;
            }
            break;
        }
    }
    return z;
}

/* Unsigned exact division: |a| = q * |b| + r, 0 <= r < |b|. Requires b != 0. */
static void bi_divmod_abs(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    if (b->sign == 0) {
        fprintf(stderr, "FATAL: division by zero\n");
        exit(2);
    }
    BigInt q, r, b_abs;
    bi_init(&q);
    bi_init(&r);
    bi_init(&b_abs);
    bi_copy(&b_abs, b);
    bi_abs(&b_abs);

    if (a->sign == 0 || bi_cmp_abs(a, &b_abs) < 0) {
        if (q_out) bi_zero(q_out);
        if (r_out) {
            bi_copy(r_out, a);
            bi_abs(r_out);
        }
        bi_free(&q);
        bi_free(&r);
        bi_free(&b_abs);
        return;
    }

    /* Fast single-limb divisor path */
    if (b_abs.len == 1u) {
        uint64_t dv = b_abs.d[0];
        bi_reserve(&q, a->len);
        uint64_t rem = 0;
        for (size_t i = a->len; i > 0; i--) {
            uint64_t cur = (rem << BI_BITS) | (uint64_t)a->d[i - 1u];
            q.d[i - 1u] = (uint32_t)(cur / dv);
            rem = cur % dv;
        }
        q.len = a->len;
        q.sign = 1;
        bi_trim(&q);
        bi_set_i64(&r, (int64_t)rem);
        if (q_out) bi_copy(q_out, &q);
        if (r_out) bi_copy(r_out, &r);
        bi_free(&q);
        bi_free(&r);
        bi_free(&b_abs);
        return;
    }

    /* General binary long division (100% exact, simple, overflow-free) */
    size_t nbits = bi_bitlen(a);
    for (size_t idx = nbits; idx > 0; idx--) {
        bi_shl1(&r);
        if (bi_get_bit(a, idx - 1u)) {
            bi_add_u32_abs(&r, 1u);
        }
        if (bi_cmp_abs(&r, &b_abs) >= 0) {
            bi_sub_abs(&r, &r, &b_abs);
            bi_set_bit(&q, idx - 1u);
        }
    }
    bi_trim(&q);
    bi_trim(&r);
    if (q_out) bi_copy(q_out, &q);
    if (r_out) bi_copy(r_out, &r);
    bi_free(&q);
    bi_free(&r);
    bi_free(&b_abs);
}

/* Exact Stein binary GCD: out = gcd(|a|, |b|) >= 0 */
static void bi_gcd(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt u, v;
    bi_init(&u);
    bi_init(&v);
    bi_copy(&u, a);
    bi_copy(&v, b);
    bi_abs(&u);
    bi_abs(&v);

    if (u.sign == 0) {
        bi_copy(out, &v);
        bi_free(&u);
        bi_free(&v);
        return;
    }
    if (v.sign == 0) {
        bi_copy(out, &u);
        bi_free(&u);
        bi_free(&v);
        return;
    }

    size_t uz = bi_ctz(&u);
    size_t vz = bi_ctz(&v);
    size_t shift = (uz < vz) ? uz : vz;
    bi_shr_bits(&u, uz);
    bi_shr_bits(&v, vz);

    while (v.sign != 0) {
        int c = bi_cmp_abs(&u, &v);
        if (c > 0) {
            BigInt t = u;
            u = v;
            v = t;
        }
        bi_sub_abs(&v, &v, &u);
        if (v.sign != 0) {
            bi_shr_bits(&v, bi_ctz(&v));
        }
    }
    bi_shl_bits(&u, shift);
    bi_copy(out, &u);
    bi_free(&u);
    bi_free(&v);
}

static bool bi_parse_dec(BigInt *out, const char *s, size_t slen) {
    if (slen == 0) return false;
    size_t pos = 0;
    int sign = 1;
    if (s[pos] == '-') {
        sign = -1;
        pos++;
    } else if (s[pos] == '+') {
        pos++;
    }
    if (pos >= slen) return false;
    bi_zero(out);
    for (; pos < slen; pos++) {
        if (!isdigit((unsigned char)s[pos])) return false;
        bi_mul_u32(out, 10u);
        uint32_t dig = (uint32_t)(s[pos] - '0');
        if (dig > 0u) {
            if (out->sign == 0) {
                bi_set_i64(out, (int64_t)dig);
            } else {
                bi_add_u32_abs(out, dig);
            }
        }
    }
    if (out->sign != 0) out->sign = sign;
    return true;
}

/* =========================================================================
 * 2. Exact Arbitrary-Precision Rational (BigRat: reduced num/den, den > 0)
 * ========================================================================= */

typedef struct {
    BigInt num;
    BigInt den;
} BigRat;

static void br_init(BigRat *r) {
    bi_init(&r->num);
    bi_init(&r->den);
    bi_set_i64(&r->den, 1);
}

static void br_free(BigRat *r) {
    bi_free(&r->num);
    bi_free(&r->den);
}

static void br_normalize(BigRat *r) {
    if (r->den.sign == 0) {
        fprintf(stderr, "FATAL: BigRat zero denominator\n");
        exit(2);
    }
    if (r->num.sign == 0) {
        bi_set_i64(&r->den, 1);
        return;
    }
    if (r->den.sign < 0) {
        bi_neg(&r->num);
        bi_neg(&r->den);
    }
    /* Skip GCD if denominator is 1 */
    if (r->den.len == 1u && r->den.d[0] == 1u) return;
    BigInt g;
    bi_init(&g);
    bi_gcd(&g, &r->num, &r->den);
    if (!(g.len == 1u && g.d[0] == 1u)) {
        int s = r->num.sign;
        BigInt qn, qd;
        bi_init(&qn);
        bi_init(&qd);
        bi_divmod_abs(&r->num, &g, &qn, NULL);
        bi_divmod_abs(&r->den, &g, &qd, NULL);
        qn.sign = s;
        bi_copy(&r->num, &qn);
        bi_copy(&r->den, &qd);
        bi_free(&qn);
        bi_free(&qd);
    }
    bi_free(&g);
}

static void br_set_i64(BigRat *r, int64_t n, int64_t d) {
    bi_set_i64(&r->num, n);
    bi_set_i64(&r->den, d);
    br_normalize(r);
}

static void br_set_bi(BigRat *r, const BigInt *n) {
    bi_copy(&r->num, n);
    bi_set_i64(&r->den, 1);
}

static void br_copy(BigRat *dst, const BigRat *src) {
    if (dst == src) return;
    bi_copy(&dst->num, &src->num);
    bi_copy(&dst->den, &src->den);
}

static void br_neg(BigRat *r) {
    bi_neg(&r->num);
}

static void br_abs(BigRat *r) {
    bi_abs(&r->num);
}

static int br_cmp(const BigRat *a, const BigRat *b) {
    if (a->num.sign != b->num.sign) return (a->num.sign < b->num.sign) ? -1 : 1;
    if (a->num.sign == 0) return 0;
    BigInt lhs, rhs;
    bi_init(&lhs);
    bi_init(&rhs);
    bi_mul(&lhs, &a->num, &b->den);
    bi_mul(&rhs, &b->num, &a->den);
    int c = bi_cmp(&lhs, &rhs);
    bi_free(&lhs);
    bi_free(&rhs);
    return c;
}

static bool br_eq(const BigRat *a, const BigRat *b) {
    return bi_cmp(&a->num, &b->num) == 0 && bi_cmp(&a->den, &b->den) == 0;
}

static void br_add(BigRat *out, const BigRat *a, const BigRat *b) {
    if (a->num.sign == 0) {
        br_copy(out, b);
        return;
    }
    if (b->num.sign == 0) {
        br_copy(out, a);
        return;
    }
    BigInt t1, t2, num, den;
    bi_init(&t1);
    bi_init(&t2);
    bi_init(&num);
    bi_init(&den);
    bi_mul(&t1, &a->num, &b->den);
    bi_mul(&t2, &b->num, &a->den);
    bi_add(&num, &t1, &t2);
    bi_mul(&den, &a->den, &b->den);
    bi_copy(&out->num, &num);
    bi_copy(&out->den, &den);
    bi_free(&t1);
    bi_free(&t2);
    bi_free(&num);
    bi_free(&den);
    br_normalize(out);
}

static void br_sub(BigRat *out, const BigRat *a, const BigRat *b) {
    BigRat nb;
    br_init(&nb);
    br_copy(&nb, b);
    br_neg(&nb);
    br_add(out, a, &nb);
    br_free(&nb);
}

static void br_mul(BigRat *out, const BigRat *a, const BigRat *b) {
    if (a->num.sign == 0 || b->num.sign == 0) {
        br_set_i64(out, 0, 1);
        return;
    }
    BigInt num, den;
    bi_init(&num);
    bi_init(&den);
    bi_mul(&num, &a->num, &b->num);
    bi_mul(&den, &a->den, &b->den);
    bi_copy(&out->num, &num);
    bi_copy(&out->den, &den);
    bi_free(&num);
    bi_free(&den);
    br_normalize(out);
}

static void br_div(BigRat *out, const BigRat *a, const BigRat *b) {
    if (b->num.sign == 0) {
        fprintf(stderr, "FATAL: BigRat division by zero\n");
        exit(2);
    }
    if (a->num.sign == 0) {
        br_set_i64(out, 0, 1);
        return;
    }
    BigInt num, den;
    bi_init(&num);
    bi_init(&den);
    bi_mul(&num, &a->num, &b->den);
    bi_mul(&den, &a->den, &b->num);
    bi_copy(&out->num, &num);
    bi_copy(&out->den, &den);
    bi_free(&num);
    bi_free(&den);
    br_normalize(out);
}

static bool br_parse_str(BigRat *out, const char *s) {
    if (!s || !*s) return false;
    const char *slash = strchr(s, '/');
    if (!slash) {
        if (!bi_parse_dec(&out->num, s, strlen(s))) return false;
        bi_set_i64(&out->den, 1);
        return true;
    }
    size_t nlen = (size_t)(slash - s);
    size_t dlen = strlen(slash + 1);
    if (!bi_parse_dec(&out->num, s, nlen)) return false;
    if (!bi_parse_dec(&out->den, slash + 1, dlen)) return false;
    if (out->den.sign <= 0) return false;
    br_normalize(out);
    return true;
}

/* =========================================================================
 * 3. Exact Rational Univariate Polynomials over Q[E]
 * ========================================================================= */

typedef struct {
    size_t len;
    BigRat *c;
} Poly;

static void poly_init(Poly *p, size_t len) {
    p->len = len;
    if (len > 0) {
        p->c = (BigRat *)xmalloc(len * sizeof(BigRat));
        for (size_t i = 0; i < len; i++) br_init(&p->c[i]);
    } else {
        p->c = NULL;
    }
}

static void poly_free(Poly *p) {
    for (size_t i = 0; i < p->len; i++) br_free(&p->c[i]);
    free(p->c);
    p->c = NULL;
    p->len = 0;
}

static void poly_trim(Poly *p) {
    while (p->len > 0 && p->c[p->len - 1].num.sign == 0) {
        br_free(&p->c[p->len - 1]);
        p->len--;
    }
}

static void poly_copy(Poly *dst, const Poly *src) {
    poly_free(dst);
    poly_init(dst, src->len);
    for (size_t i = 0; i < src->len; i++) br_copy(&dst->c[i], &src->c[i]);
}

static void poly_add_scaled(Poly *acc, const Poly *b, const BigRat *scale) {
    if (scale->num.sign == 0 || b->len == 0) return;
    if (b->len > acc->len) {
        size_t old = acc->len;
        acc->c = (BigRat *)xrealloc(acc->c, b->len * sizeof(BigRat));
        for (size_t i = old; i < b->len; i++) br_init(&acc->c[i]);
        acc->len = b->len;
    }
    BigRat prod;
    br_init(&prod);
    for (size_t i = 0; i < b->len; i++) {
        if (b->c[i].num.sign != 0) {
            br_mul(&prod, &b->c[i], scale);
            br_add(&acc->c[i], &acc->c[i], &prod);
        }
    }
    br_free(&prod);
    poly_trim(acc);
}

static void poly_add_x_scaled(Poly *acc, const Poly *b, const BigRat *scale) {
    if (scale->num.sign == 0 || b->len == 0) return;
    size_t need = b->len + 1u;
    if (need > acc->len) {
        size_t old = acc->len;
        acc->c = (BigRat *)xrealloc(acc->c, need * sizeof(BigRat));
        for (size_t i = old; i < need; i++) br_init(&acc->c[i]);
        acc->len = need;
    }
    BigRat prod;
    br_init(&prod);
    for (size_t i = 0; i < b->len; i++) {
        if (b->c[i].num.sign != 0) {
            br_mul(&prod, &b->c[i], scale);
            br_add(&acc->c[i + 1u], &acc->c[i + 1u], &prod);
        }
    }
    br_free(&prod);
    poly_trim(acc);
}

/* Exact centered Taylor shift: out(dE) = p(x0 + dE) via synthetic division */
static void poly_shift(Poly *out, const Poly *p, const BigRat *x0) {
    poly_free(out);
    if (p->len == 0) return;
    size_t n = p->len;
    poly_init(out, n);
    Poly work;
    poly_init(&work, 0);
    poly_copy(&work, p);

    BigRat term;
    br_init(&term);
    for (size_t k = 0; k < n; k++) {
        for (size_t i = n - 1u; i > k; i--) {
            br_mul(&term, &work.c[i], x0);
            br_add(&work.c[i - 1u], &work.c[i - 1u], &term);
        }
        br_copy(&out->c[k], &work.c[k]);
    }
    br_free(&term);
    poly_free(&work);
    poly_trim(out);
}

/* =========================================================================
 * 4. Quantum Bootstrap Exact Operators (Heisenberg Recursion, LDL^T, Boxes)
 * ========================================================================= */

static void moments_harmonic(const BigRat *E, const BigRat *mu, int K, BigRat *m) {
    /* m[0..K] where m[s] = <x^{2s}> for H = p^2 + mu*x^2 (g = 0) */
    br_set_i64(&m[0], 1, 1);
    BigRat four_mu, c_e, c_t, t1, t2;
    br_init(&four_mu);
    br_init(&c_e);
    br_init(&c_t);
    br_init(&t1);
    br_init(&t2);
    BigRat four;
    br_init(&four);
    br_set_i64(&four, 4, 1);
    br_mul(&four_mu, &four, mu);

    for (int s = 1; s <= K; s++) {
        int64_t t = 2 * (int64_t)s - 1;
        /* 4*(t+1)*mu * m[s] = 4*t*E*m[s-1] + t*(t-1)*(t-2)*m[s-2] */
        br_set_i64(&c_e, 4 * t, 1);
        br_mul(&t1, &c_e, E);
        br_mul(&t1, &t1, &m[s - 1]);
        if (s >= 2) {
            br_set_i64(&c_t, t * (t - 1) * (t - 2), 1);
            br_mul(&t2, &c_t, &m[s - 2]);
            br_add(&t1, &t1, &t2);
        }
        BigRat denom;
        br_init(&denom);
        br_set_i64(&denom, t + 1, 1);
        br_mul(&denom, &denom, &four_mu);
        br_div(&m[s], &t1, &denom);
        br_free(&denom);
    }
    br_free(&four);
    br_free(&four_mu);
    br_free(&c_e);
    br_free(&c_t);
    br_free(&t1);
    br_free(&t2);
}

static void moments_anharmonic(const BigRat *E, const BigRat *m2, const BigRat *mu, const BigRat *g, int K, BigRat *m) {
    /* m[0..K] where m[s] = <x^{2s}> for H = p^2 + mu*x^2 + g*x^4 (g != 0) */
    br_set_i64(&m[0], 1, 1);
    if (K >= 1) br_copy(&m[1], m2);
    BigRat c1, c2, c3, t1, t2, t3, denom;
    br_init(&c1);
    br_init(&c2);
    br_init(&c3);
    br_init(&t1);
    br_init(&t2);
    br_init(&t3);
    br_init(&denom);
    for (int s = 2; s <= K; s++) {
        int64_t t = 2 * (int64_t)s - 3;
        /* 4*(t+2)*g*m[s] = 4*t*E*m[s-2] + t*(t-1)*(t-2)*m[s-3] - 4*(t+1)*mu*m[s-1] */
        br_set_i64(&c1, 4 * t, 1);
        br_mul(&t1, &c1, E);
        br_mul(&t1, &t1, &m[s - 2]);

        if (s >= 3) {
            br_set_i64(&c2, t * (t - 1) * (t - 2), 1);
            br_mul(&t2, &c2, &m[s - 3]);
            br_add(&t1, &t1, &t2);
        }

        br_set_i64(&c3, 4 * (t + 1), 1);
        br_mul(&t3, &c3, mu);
        br_mul(&t3, &t3, &m[s - 1]);
        br_sub(&t1, &t1, &t3);

        br_set_i64(&denom, 4 * (t + 2), 1);
        br_mul(&denom, &denom, g);
        br_div(&m[s], &t1, &denom);
    }
    br_free(&c1);
    br_free(&c2);
    br_free(&c3);
    br_free(&t1);
    br_free(&t2);
    br_free(&t3);
    br_free(&denom);
}

static void compile_moment_polys_anharmonic(const BigRat *mu, const BigRat *g, int K, Poly *A, Poly *B) {
    /* m_{2s}(E, m_2) = A[s](E) + B[s](E) * m_2 for s = 0..K */
    for (int s = 0; s <= K; s++) {
        poly_init(&A[s], 0);
        poly_init(&B[s], 0);
    }
    poly_init(&A[0], 1);
    br_set_i64(&A[0].c[0], 1, 1);
    if (K >= 1) {
        poly_init(&B[1], 1);
        br_set_i64(&B[1].c[0], 1, 1);
    }
    BigRat denom, sc_e, sc_t, sc_mu, tmp;
    br_init(&denom);
    br_init(&sc_e);
    br_init(&sc_t);
    br_init(&sc_mu);
    br_init(&tmp);

    for (int s = 2; s <= K; s++) {
        int64_t t = 2 * (int64_t)s - 3;
        br_set_i64(&denom, 4 * (t + 2), 1);
        br_mul(&denom, &denom, g);

        /* sc_e = 4*t / denom */
        br_set_i64(&tmp, 4 * t, 1);
        br_div(&sc_e, &tmp, &denom);

        /* sc_mu = -4*(t+1)*mu / denom */
        br_set_i64(&tmp, -4 * (t + 1), 1);
        br_mul(&tmp, &tmp, mu);
        br_div(&sc_mu, &tmp, &denom);

        poly_add_x_scaled(&A[s], &A[s - 2], &sc_e);
        poly_add_x_scaled(&B[s], &B[s - 2], &sc_e);
        poly_add_scaled(&A[s], &A[s - 1], &sc_mu);
        poly_add_scaled(&B[s], &B[s - 1], &sc_mu);

        if (s >= 3) {
            br_set_i64(&tmp, t * (t - 1) * (t - 2), 1);
            br_div(&sc_t, &tmp, &denom);
            poly_add_scaled(&A[s], &A[s - 3], &sc_t);
            poly_add_scaled(&B[s], &B[s - 3], &sc_t);
        }
    }

    br_free(&denom);
    br_free(&sc_e);
    br_free(&sc_t);
    br_free(&sc_mu);
    br_free(&tmp);
}

static void exact_quad_form_moments(const BigRat *m, const BigInt *v, int K, BigRat *out) {
    /* Compute v^T M^(K) v = sum_{i,j: i+j even} v_i v_j m_{(i+j)/2} */
    BigInt *c = (BigInt *)xmalloc((size_t)(K + 1) * sizeof(BigInt));
    for (int s = 0; s <= K; s++) bi_init(&c[s]);
    BigInt prod;
    bi_init(&prod);
    for (int i = 0; i <= K; i++) {
        if (v[i].sign == 0) continue;
        for (int j = 0; j <= K; j++) {
            if (((i + j) & 1) == 0 && v[j].sign != 0) {
                bi_mul(&prod, &v[i], &v[j]);
                bi_add(&c[(i + j) / 2], &c[(i + j) / 2], &prod);
            }
        }
    }
    bi_free(&prod);

    br_set_i64(out, 0, 1);
    BigRat cr, term;
    br_init(&cr);
    br_init(&term);
    for (int s = 0; s <= K; s++) {
        if (c[s].sign != 0) {
            br_set_bi(&cr, &c[s]);
            br_mul(&term, &cr, &m[s]);
            br_add(out, out, &term);
        }
        bi_free(&c[s]);
    }
    free(c);
    br_free(&cr);
    br_free(&term);
}

static void box_upper_bound_anharmonic(
    const BigInt *v,
    int K,
    const BigRat *E_lo,
    const BigRat *E_hi,
    const BigRat *m2_lo,
    const BigRat *m2_hi,
    const Poly *A,
    const Poly *B,
    BigRat *q_upper_out,
    BigRat *q_center_out
) {
    /* Exact rational continuum upper bound over [E_lo, E_hi] x [m2_lo, m2_hi] */
    BigRat half, E_c, r_E, m2_c, r_m;
    br_init(&half);
    br_init(&E_c);
    br_init(&r_E);
    br_init(&m2_c);
    br_init(&r_m);
    br_set_i64(&half, 1, 2);

    br_add(&E_c, E_lo, E_hi);
    br_mul(&E_c, &E_c, &half);
    br_sub(&r_E, E_hi, E_lo);
    br_mul(&r_E, &r_E, &half);

    br_add(&m2_c, m2_lo, m2_hi);
    br_mul(&m2_c, &m2_c, &half);
    br_sub(&r_m, m2_hi, m2_lo);
    br_mul(&r_m, &r_m, &half);

    BigInt *c = (BigInt *)xmalloc((size_t)(K + 1) * sizeof(BigInt));
    for (int s = 0; s <= K; s++) bi_init(&c[s]);
    BigInt prod;
    bi_init(&prod);
    for (int i = 0; i <= K; i++) {
        if (v[i].sign == 0) continue;
        for (int j = 0; j <= K; j++) {
            if (((i + j) & 1) == 0 && v[j].sign != 0) {
                bi_mul(&prod, &v[i], &v[j]);
                bi_add(&c[(i + j) / 2], &c[(i + j) / 2], &prod);
            }
        }
    }
    bi_free(&prod);

    Poly Pv, Rv, p, q;
    poly_init(&Pv, 0);
    poly_init(&Rv, 0);
    poly_init(&p, 0);
    poly_init(&q, 0);
    BigRat cr;
    br_init(&cr);
    for (int s = 0; s <= K; s++) {
        if (c[s].sign != 0) {
            br_set_bi(&cr, &c[s]);
            poly_add_scaled(&Pv, &A[s], &cr);
            poly_add_scaled(&Rv, &B[s], &cr);
        }
        bi_free(&c[s]);
    }
    free(c);
    br_free(&cr);

    poly_shift(&p, &Pv, &E_c);
    poly_shift(&q, &Rv, &E_c);

    size_t max_len = (p.len > q.len) ? p.len : q.len;
    BigRat zero, term, lin, abs_lin, abs_q, rE_pow;
    br_init(&zero);
    br_init(&term);
    br_init(&lin);
    br_init(&abs_lin);
    br_init(&abs_q);
    br_init(&rE_pow);
    br_set_i64(&zero, 0, 1);

    const BigRat *p0 = (p.len > 0) ? &p.c[0] : &zero;
    const BigRat *q0 = (q.len > 0) ? &q.c[0] : &zero;

    br_mul(&term, q0, &m2_c);
    br_add(q_center_out, p0, &term);

    br_copy(&abs_q, q0);
    br_abs(&abs_q);
    br_mul(&term, &abs_q, &r_m);
    br_add(q_upper_out, q_center_out, &term);

    br_copy(&rE_pow, &r_E);
    for (size_t d = 1; d < max_len; d++) {
        const BigRat *pd = (d < p.len) ? &p.c[d] : &zero;
        const BigRat *qd = (d < q.len) ? &q.c[d] : &zero;
        br_mul(&term, qd, &m2_c);
        br_add(&lin, pd, &term);
        br_copy(&abs_lin, &lin);
        br_abs(&abs_lin);

        br_copy(&abs_q, qd);
        br_abs(&abs_q);
        br_mul(&term, &abs_q, &r_m);
        br_add(&abs_lin, &abs_lin, &term);

        br_mul(&term, &abs_lin, &rE_pow);
        br_add(q_upper_out, q_upper_out, &term);
        br_mul(&rE_pow, &rE_pow, &r_E);
    }

    br_free(&zero);
    br_free(&term);
    br_free(&lin);
    br_free(&abs_lin);
    br_free(&abs_q);
    br_free(&rE_pow);
    poly_free(&Pv);
    poly_free(&Rv);
    poly_free(&p);
    poly_free(&q);
    br_free(&half);
    br_free(&E_c);
    br_free(&r_E);
    br_free(&m2_c);
    br_free(&r_m);
}

/* Exact rational symmetric LDL^T check: returns true iff block M (n x n) is PSD (and strict_pd if requested) */
static bool exact_block_psd_ldlt(const BigRat *m_even, int K, bool odd_block, bool require_strict_pd) {
    int n = odd_block ? ((K + 1) / 2) : ((K / 2) + 1);
    if (n <= 0) return true;

    BigRat *S = (BigRat *)xmalloc((size_t)n * (size_t)n * sizeof(BigRat));
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            br_init(&S[i * n + j]);
            int idx = odd_block ? (i + j + 1) : (i + j);
            br_copy(&S[i * n + j], &m_even[idx]);
        }
    }

    bool ok = true;
    BigRat lik, prod;
    br_init(&lik);
    br_init(&prod);

    for (int k = 0; k < n && ok; k++) {
        BigRat *piv = &S[k * n + k];
        if (piv->num.sign < 0) {
            ok = false;
            break;
        }
        if (piv->num.sign == 0) {
            if (require_strict_pd) {
                ok = false;
                break;
            }
            for (int j = k + 1; j < n; j++) {
                if (S[k * n + j].num.sign != 0) {
                    ok = false;
                    break;
                }
            }
            continue;
        }
        for (int i = k + 1; i < n; i++) {
            if (S[i * n + k].num.sign == 0) continue;
            br_div(&lik, &S[i * n + k], piv);
            for (int j = i; j < n; j++) {
                if (S[k * n + j].num.sign != 0) {
                    br_mul(&prod, &lik, &S[k * n + j]);
                    br_sub(&S[i * n + j], &S[i * n + j], &prod);
                    br_copy(&S[j * n + i], &S[i * n + j]);
                }
            }
            br_set_i64(&S[i * n + k], 0, 1);
            br_set_i64(&S[k * n + i], 0, 1);
        }
    }

    br_free(&lik);
    br_free(&prod);
    for (int i = 0; i < n * n; i++) br_free(&S[i]);
    free(S);
    return ok;
}

static bool exact_hankel_is_psd(const BigRat *m_even, int K, bool require_strict_pd) {
    return exact_block_psd_ldlt(m_even, K, false, require_strict_pd) &&
           exact_block_psd_ldlt(m_even, K, true, require_strict_pd);
}

/* =========================================================================
 * 5. Minimal Strict Recursive-Descent JSON Parser (Zero Floats!)
 * ========================================================================= */

typedef enum {
    J_NULL,
    J_BOOL,
    J_NUM,    /* stored verbatim as string (integers parsed as BigInt; floats never used in exact checks) */
    J_STR,
    J_ARR,
    J_OBJ
} JType;

typedef struct JVal JVal;

typedef struct {
    char *key;
    JVal *val;
} JMember;

struct JVal {
    JType type;
    bool bval;
    char *sval;
    JVal **items;
    size_t len;
    JMember *members;
};

static void jval_free(JVal *v) {
    if (!v) return;
    free(v->sval);
    if (v->type == J_ARR) {
        for (size_t i = 0; i < v->len; i++) jval_free(v->items[i]);
        free(v->items);
    } else if (v->type == J_OBJ) {
        for (size_t i = 0; i < v->len; i++) {
            free(v->members[i].key);
            jval_free(v->members[i].val);
        }
        free(v->members);
    }
    free(v);
}

typedef struct {
    const char *src;
    size_t len;
    size_t pos;
} JParser;

static void jp_skip_ws(JParser *p) {
    while (p->pos < p->len && isspace((unsigned char)p->src[p->pos])) p->pos++;
}

static char *jp_parse_raw_str(JParser *p) {
    if (p->pos >= p->len || p->src[p->pos] != '"') return NULL;
    p->pos++;
    size_t cap = 32u, len = 0;
    char *buf = (char *)xmalloc(cap);
    while (p->pos < p->len) {
        char c = p->src[p->pos++];
        if (c == '"') {
            buf[len] = '\0';
            return buf;
        }
        if (c == '\\') {
            if (p->pos >= p->len) {
                free(buf);
                return NULL;
            }
            char e = p->src[p->pos++];
            switch (e) {
                case '"': c = '"'; break;
                case '\\': c = '\\'; break;
                case '/': c = '/'; break;
                case 'b': c = '\b'; break;
                case 'f': c = '\f'; break;
                case 'n': c = '\n'; break;
                case 'r': c = '\r'; break;
                case 't': c = '\t'; break;
                case 'u':
                    if (p->pos + 4u > p->len) { free(buf); return NULL; }
                    for (size_t h = 0; h < 4u; h++) {
                        if (!isxdigit((unsigned char)p->src[p->pos + h])) {
                            free(buf);
                            return NULL;
                        }
                    }
                    p->pos += 4u;
                    c = '?';
                    break;
                default:
                    free(buf);
                    return NULL;
            }
        }
        if (len + 2u > cap) {
            cap *= 2u;
            buf = (char *)xrealloc(buf, cap);
        }
        buf[len++] = c;
    }
    free(buf);
    return NULL;
}

static JVal *jp_parse_val(JParser *p, int depth);

static JVal *jp_parse_arr(JParser *p, int depth) {
    p->pos++; /* skip '[' */
    jp_skip_ws(p);
    JVal *v = (JVal *)xcalloc(1u, sizeof(JVal));
    v->type = J_ARR;
    if (p->pos < p->len && p->src[p->pos] == ']') {
        p->pos++;
        return v;
    }
    size_t cap = 8u;
    v->items = (JVal **)xmalloc(cap * sizeof(JVal *));
    while (1) {
        jp_skip_ws(p);
        JVal *item = jp_parse_val(p, depth + 1);
        if (!item) { jval_free(v); return NULL; }
        if (v->len == cap) {
            cap *= 2u;
            v->items = (JVal **)xrealloc(v->items, cap * sizeof(JVal *));
        }
        v->items[v->len++] = item;
        jp_skip_ws(p);
        if (p->pos < p->len && p->src[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->pos < p->len && p->src[p->pos] == ']') {
            p->pos++;
            return v;
        }
        jval_free(v);
        return NULL;
    }
}

static JVal *jp_parse_obj(JParser *p, int depth) {
    p->pos++; /* skip '{' */
    jp_skip_ws(p);
    JVal *v = (JVal *)xcalloc(1u, sizeof(JVal));
    v->type = J_OBJ;
    if (p->pos < p->len && p->src[p->pos] == '}') {
        p->pos++;
        return v;
    }
    size_t cap = 8u;
    v->members = (JMember *)xmalloc(cap * sizeof(JMember));
    while (1) {
        jp_skip_ws(p);
        char *key = jp_parse_raw_str(p);
        if (!key) { jval_free(v); return NULL; }
        for (size_t k = 0; k < v->len; k++) {
            if (strcmp(v->members[k].key, key) == 0) {
                free(key);
                jval_free(v);
                return NULL;
            }
        }
        jp_skip_ws(p);
        if (p->pos >= p->len || p->src[p->pos] != ':') {
            free(key);
            jval_free(v);
            return NULL;
        }
        p->pos++;
        jp_skip_ws(p);
        JVal *val = jp_parse_val(p, depth + 1);
        if (!val) {
            free(key);
            jval_free(v);
            return NULL;
        }
        if (v->len == cap) {
            cap *= 2u;
            v->members = (JMember *)xrealloc(v->members, cap * sizeof(JMember));
        }
        v->members[v->len].key = key;
        v->members[v->len].val = val;
        v->len++;
        jp_skip_ws(p);
        if (p->pos < p->len && p->src[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->pos < p->len && p->src[p->pos] == '}') {
            p->pos++;
            return v;
        }
        jval_free(v);
        return NULL;
    }
}

static JVal *jp_parse_val(JParser *p, int depth) {
    if (depth > 64) return NULL;
    jp_skip_ws(p);
    if (p->pos >= p->len) return NULL;
    char c = p->src[p->pos];
    if (c == '{') return jp_parse_obj(p, depth);
    if (c == '[') return jp_parse_arr(p, depth);
    if (c == '"') {
        char *s = jp_parse_raw_str(p);
        if (!s) return NULL;
        JVal *v = (JVal *)xcalloc(1u, sizeof(JVal));
        v->type = J_STR;
        v->sval = s;
        return v;
    }
    if (c == 't' && p->pos + 4u <= p->len && memcmp(p->src + p->pos, "true", 4u) == 0) {
        p->pos += 4u;
        JVal *v = (JVal *)xcalloc(1u, sizeof(JVal));
        v->type = J_BOOL;
        v->bval = true;
        return v;
    }
    if (c == 'f' && p->pos + 5u <= p->len && memcmp(p->src + p->pos, "false", 5u) == 0) {
        p->pos += 5u;
        JVal *v = (JVal *)xcalloc(1u, sizeof(JVal));
        v->type = J_BOOL;
        v->bval = false;
        return v;
    }
    if (c == 'n' && p->pos + 4u <= p->len && memcmp(p->src + p->pos, "null", 4u) == 0) {
        p->pos += 4u;
        JVal *v = (JVal *)xcalloc(1u, sizeof(JVal));
        v->type = J_NULL;
        return v;
    }
    if (c == '-' || isdigit((unsigned char)c)) {
        size_t start = p->pos;
        if (p->src[p->pos] == '-') p->pos++;
        if (p->pos >= p->len || !isdigit((unsigned char)p->src[p->pos])) return NULL;
        while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) p->pos++;
        if (p->pos < p->len && p->src[p->pos] == '.') {
            p->pos++;
            if (p->pos >= p->len || !isdigit((unsigned char)p->src[p->pos])) return NULL;
            while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) p->pos++;
        }
        if (p->pos < p->len && (p->src[p->pos] == 'e' || p->src[p->pos] == 'E')) {
            p->pos++;
            if (p->pos < p->len && (p->src[p->pos] == '+' || p->src[p->pos] == '-')) p->pos++;
            if (p->pos >= p->len || !isdigit((unsigned char)p->src[p->pos])) return NULL;
            while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) p->pos++;
        }
        size_t nlen = p->pos - start;
        JVal *v = (JVal *)xcalloc(1u, sizeof(JVal));
        v->type = J_NUM;
        v->sval = (char *)xmalloc(nlen + 1u);
        memcpy(v->sval, p->src + start, nlen);
        v->sval[nlen] = '\0';
        return v;
    }
    return NULL;
}

static JVal *json_load_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot open %s\n", path);
        return NULL;
    }
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return NULL; }
    long sz = ftell(fp);
    if (sz < 0) { fclose(fp); return NULL; }
    if (fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return NULL; }
    char *buf = (char *)xmalloc((size_t)sz + 1u);
    size_t rd = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    if (rd != (size_t)sz) { free(buf); return NULL; }
    buf[sz] = '\0';

    JParser p = { buf, (size_t)sz, 0u };
    JVal *root = jp_parse_val(&p, 0);
    jp_skip_ws(&p);
    if (!root || p.pos != p.len) {
        jval_free(root);
        free(buf);
        fprintf(stderr, "ERROR: JSON parse failure in %s\n", path);
        return NULL;
    }
    free(buf);
    return root;
}

static const JVal *jobj_get(const JVal *obj, const char *key) {
    if (!obj || obj->type != J_OBJ) return NULL;
    for (size_t i = 0; i < obj->len; i++) {
        if (strcmp(obj->members[i].key, key) == 0) return obj->members[i].val;
    }
    return NULL;
}

static bool jval_to_int(const JVal *v, int *out) {
    if (!v || v->type != J_NUM || !v->sval) return false;
    const char *s = v->sval;
    if (*s == '\0') return false;
    int sign = 1;
    if (*s == '-') { sign = -1; s++; }
    if (!isdigit((unsigned char)*s)) return false;
    int64_t acc = 0;
    while (*s) {
        if (!isdigit((unsigned char)*s)) return false;
        int d = *s - '0';
        if (acc > (INT_MAX - d) / 10) return false;
        acc = acc * 10 + d;
        s++;
    }
    *out = (int)(sign * acc);
    return true;
}

static bool jval_to_rat(const JVal *v, BigRat *out) {
    if (!v || v->type != J_STR || !v->sval) return false;
    return br_parse_str(out, v->sval);
}

static BigInt *jval_to_bi_vec(const JVal *arr, int expected_len) {
    if (!arr || arr->type != J_ARR || (int)arr->len != expected_len) return NULL;
    BigInt *vec = (BigInt *)xmalloc((size_t)expected_len * sizeof(BigInt));
    for (int i = 0; i < expected_len; i++) bi_init(&vec[i]);
    for (int i = 0; i < expected_len; i++) {
        const JVal *it = arr->items[i];
        if (!it || it->type != J_NUM || !it->sval || !bi_parse_dec(&vec[i], it->sval, strlen(it->sval))) {
            for (int j = 0; j < expected_len; j++) bi_free(&vec[j]);
            free(vec);
            return NULL;
        }
    }
    return vec;
}

static void free_bi_vec(BigInt *vec, int len) {
    if (!vec) return;
    for (int i = 0; i < len; i++) bi_free(&vec[i]);
    free(vec);
}

/* =========================================================================
 * 6. Fail-Closed Certificate Verifiers
 * ========================================================================= */

typedef struct {
    BigRat E_lo, E_hi, m2_lo, m2_hi;
} CBox;

static void cbox_init(CBox *b) {
    br_init(&b->E_lo);
    br_init(&b->E_hi);
    br_init(&b->m2_lo);
    br_init(&b->m2_hi);
}

static void cbox_free(CBox *b) {
    br_free(&b->E_lo);
    br_free(&b->E_hi);
    br_free(&b->m2_lo);
    br_free(&b->m2_hi);
}

static bool parse_cbox(const JVal *obj, CBox *b) {
    if (!obj || obj->type != J_OBJ) return false;
    if (!jval_to_rat(jobj_get(obj, "E_lo"), &b->E_lo)) return false;
    if (!jval_to_rat(jobj_get(obj, "E_hi"), &b->E_hi)) return false;
    if (!jval_to_rat(jobj_get(obj, "m2_lo"), &b->m2_lo)) return false;
    if (!jval_to_rat(jobj_get(obj, "m2_hi"), &b->m2_hi)) return false;
    if (br_cmp(&b->E_lo, &b->E_hi) >= 0) return false;
    if (br_cmp(&b->m2_lo, &b->m2_hi) >= 0) return false;
    return true;
}

static void cbox_area(const CBox *b, BigRat *area) {
    BigRat dE, dm;
    br_init(&dE);
    br_init(&dm);
    br_sub(&dE, &b->E_hi, &b->E_lo);
    br_sub(&dm, &b->m2_hi, &b->m2_lo);
    br_mul(area, &dE, &dm);
    br_free(&dE);
    br_free(&dm);
}

static bool cbox_inside(const CBox *inner, const CBox *outer) {
    return br_cmp(&outer->E_lo, &inner->E_lo) <= 0 &&
           br_cmp(&inner->E_hi, &outer->E_hi) <= 0 &&
           br_cmp(&outer->m2_lo, &inner->m2_lo) <= 0 &&
           br_cmp(&inner->m2_hi, &outer->m2_hi) <= 0;
}

static bool cbox_interior_overlap(const CBox *a, const CBox *b) {
    return br_cmp(&a->E_lo, &b->E_hi) < 0 &&
           br_cmp(&b->E_lo, &a->E_hi) < 0 &&
           br_cmp(&a->m2_lo, &b->m2_hi) < 0 &&
           br_cmp(&b->m2_lo, &a->m2_hi) < 0;
}

static bool verify_excluded_item(
    const JVal *item,
    size_t item_idx,
    int K_max,
    const CBox *root,
    const Poly *A,
    const Poly *B,
    CBox *box_out,
    BigRat *area_out
) {
    int K_c = 0;
    BigRat q_up, q_cen, decl_up, decl_cen;
    br_init(&q_up);
    br_init(&q_cen);
    br_init(&decl_up);
    br_init(&decl_cen);

    bool ok = true;
    if (!item || item->type != J_OBJ ||
        !parse_cbox(jobj_get(item, "box"), box_out) ||
        !jval_to_int(jobj_get(item, "K"), &K_c) || K_c < 1 || K_c > K_max ||
        !jval_to_rat(jobj_get(item, "q_upper"), &decl_up) ||
        !jval_to_rat(jobj_get(item, "q_center"), &decl_cen)) {
        fprintf(stderr, "FAIL: malformed excluded box entry %zu\n", item_idx);
        ok = false;
    }
    if (ok && !cbox_inside(box_out, root)) {
        fprintf(stderr, "FAIL: excluded box %zu escapes root_box\n", item_idx);
        ok = false;
    }
    BigInt *v = NULL;
    if (ok) {
        v = jval_to_bi_vec(jobj_get(item, "witness"), K_c + 1);
        if (!v) {
            fprintf(stderr, "FAIL: invalid witness vector at excluded box %zu\n", item_idx);
            ok = false;
        }
    }
    if (ok) {
        bool nonzero = false;
        for (int t = 0; t <= K_c; t++) {
            if (v[t].sign != 0) { nonzero = true; break; }
        }
        if (!nonzero) {
            fprintf(stderr, "FAIL: zero witness at excluded box %zu\n", item_idx);
            ok = false;
        }
    }
    if (ok) {
        box_upper_bound_anharmonic(
            v, K_c,
            &box_out->E_lo, &box_out->E_hi,
            &box_out->m2_lo, &box_out->m2_hi,
            A, B, &q_up, &q_cen
        );
        if (q_up.num.sign >= 0) {
            fprintf(stderr, "FAIL: continuum upper bound Q_upper >= 0 at excluded box %zu\n", item_idx);
            ok = false;
        } else if (!br_eq(&q_up, &decl_up) || !br_eq(&q_cen, &decl_cen)) {
            fprintf(stderr, "FAIL: declared q_upper/q_center mismatch at excluded box %zu\n", item_idx);
            ok = false;
        } else {
            cbox_area(box_out, area_out);
        }
    }
    if (v) free_bi_vec(v, K_c + 1);
    br_free(&q_up);
    br_free(&q_cen);
    br_free(&decl_up);
    br_free(&decl_cen);
    return ok;
}

static bool verify_single_region_cert(const JVal *cert, size_t *excluded_out) {
    if (!cert || cert->type != J_OBJ) return false;
    BigRat mu, g;
    br_init(&mu);
    br_init(&g);
    int K_max = 0;
    CBox root;
    cbox_init(&root);

    bool ok = true;
    if (!jval_to_rat(jobj_get(cert, "mu"), &mu) ||
        !jval_to_rat(jobj_get(cert, "g"), &g) ||
        g.num.sign == 0 ||
        !jval_to_int(jobj_get(cert, "K_max"), &K_max) || K_max < 2 || K_max > 32 ||
        !parse_cbox(jobj_get(cert, "root_box"), &root)) {
        fprintf(stderr, "FAIL: malformed region header\n");
        ok = false;
    }

    const JVal *excl_arr = jobj_get(cert, "excluded_certs");
    const JVal *surv_arr = jobj_get(cert, "surviving_boxes");
    if (ok && (!excl_arr || excl_arr->type != J_ARR || !surv_arr || surv_arr->type != J_ARR)) {
        fprintf(stderr, "FAIL: missing excluded_certs or surviving_boxes\n");
        ok = false;
    }
    if (ok) {
        const JVal *ec_v = jobj_get(cert, "excluded_count");
        if (ec_v) {
            int ec = 0;
            if (!jval_to_int(ec_v, &ec) || ec < 0 || (size_t)ec != excl_arr->len) {
                fprintf(stderr, "FAIL: excluded_count mismatch\n");
                ok = false;
            }
        }
        const JVal *sc_v = jobj_get(cert, "surviving_count");
        if (sc_v) {
            int sc = 0;
            if (!jval_to_int(sc_v, &sc) || sc < 0 || (size_t)sc != surv_arr->len) {
                fprintf(stderr, "FAIL: surviving_count mismatch\n");
                ok = false;
            }
        }
    }

    if (!ok) {
        br_free(&mu);
        br_free(&g);
        cbox_free(&root);
        return false;
    }

    Poly *A = (Poly *)xmalloc((size_t)(K_max + 1) * sizeof(Poly));
    Poly *B = (Poly *)xmalloc((size_t)(K_max + 1) * sizeof(Poly));
    compile_moment_polys_anharmonic(&mu, &g, K_max, A, B);

    size_t total_n = excl_arr->len + surv_arr->len;
    CBox *all_boxes = (CBox *)xmalloc((total_n ? total_n : 1u) * sizeof(CBox));
    for (size_t i = 0; i < total_n; i++) cbox_init(&all_boxes[i]);

    BigRat sum_area, root_area, b_area;
    br_init(&sum_area);
    br_init(&root_area);
    br_init(&b_area);
    br_set_i64(&sum_area, 0, 1);
    cbox_area(&root, &root_area);

    size_t idx = 0;
    for (size_t i = 0; i < excl_arr->len && ok; i++) {
        if (!verify_excluded_item(excl_arr->items[i], i, K_max, &root, A, B, &all_boxes[idx], &b_area)) {
            ok = false;
            break;
        }
        br_add(&sum_area, &sum_area, &b_area);
        idx++;
    }

    for (size_t i = 0; i < surv_arr->len && ok; i++) {
        if (!parse_cbox(surv_arr->items[i], &all_boxes[idx])) {
            fprintf(stderr, "FAIL: malformed surviving box %zu\n", i);
            ok = false;
            break;
        }
        if (!cbox_inside(&all_boxes[idx], &root)) {
            fprintf(stderr, "FAIL: surviving box %zu escapes root_box\n", i);
            ok = false;
            break;
        }
        cbox_area(&all_boxes[idx], &b_area);
        br_add(&sum_area, &sum_area, &b_area);
        idx++;
    }

    if (ok && !br_eq(&sum_area, &root_area)) {
        fprintf(stderr, "FAIL: exact partition area conservation violated\n");
        ok = false;
    }

    /* Exact pairwise interior non-overlap check */
    for (size_t i = 0; i < total_n && ok; i++) {
        for (size_t j = i + 1u; j < total_n; j++) {
            if (cbox_interior_overlap(&all_boxes[i], &all_boxes[j])) {
                fprintf(stderr, "FAIL: overlapping partition boxes (%zu, %zu)\n", i, j);
                ok = false;
                break;
            }
        }
    }

    if (ok && excluded_out) *excluded_out += excl_arr->len;

    for (size_t i = 0; i < total_n; i++) cbox_free(&all_boxes[i]);
    free(all_boxes);
    for (int s = 0; s <= K_max; s++) {
        poly_free(&A[s]);
        poly_free(&B[s]);
    }
    free(A);
    free(B);
    br_free(&sum_area);
    br_free(&root_area);
    br_free(&b_area);
    br_free(&mu);
    br_free(&g);
    cbox_free(&root);
    return ok;
}

static bool verify_global_bounds_block(const JVal *case_obj, const JVal *cert) {
    const JVal *gbp = jobj_get(case_obj, "global_bounds_proof");
    if (!gbp) return true; /* window case */
    BigRat mu, g, alpha, decl_ev, m2_cap, root_e_lo, root_e_hi, root_m2_lo, root_m2_hi;
    br_init(&mu);
    br_init(&g);
    br_init(&alpha);
    br_init(&decl_ev);
    br_init(&m2_cap);
    br_init(&root_e_lo);
    br_init(&root_e_hi);
    br_init(&root_m2_lo);
    br_init(&root_m2_hi);
    const JVal *rb = jobj_get(cert, "root_box");
    bool ok = jval_to_rat(jobj_get(cert, "mu"), &mu) &&
              mu.num.sign >= 0 &&
              jval_to_rat(jobj_get(cert, "g"), &g) &&
              g.num.sign > 0 &&
              jval_to_rat(jobj_get(gbp, "variational_alpha"), &alpha) &&
              alpha.num.sign > 0 &&
              jval_to_rat(jobj_get(gbp, "E_upper_variational"), &decl_ev) &&
              jval_to_rat(jobj_get(gbp, "m2_upper_virial_cap"), &m2_cap) &&
              jval_to_rat(jobj_get(rb, "E_lo"), &root_e_lo) &&
              root_e_lo.num.sign <= 0 &&
              jval_to_rat(jobj_get(rb, "E_hi"), &root_e_hi) &&
              jval_to_rat(jobj_get(rb, "m2_lo"), &root_m2_lo) &&
              root_m2_lo.num.sign <= 0 &&
              jval_to_rat(jobj_get(rb, "m2_hi"), &root_m2_hi);
    if (ok) {
        /* E_var(alpha) = alpha/2 + mu/(2*alpha) + 3*g/(4*alpha^2) */
        BigRat t1, t2, t3, two, three, four, a2, ev, vir, lhs;
        br_init(&t1); br_init(&t2); br_init(&t3);
        br_init(&two); br_init(&three); br_init(&four);
        br_init(&a2); br_init(&ev); br_init(&vir); br_init(&lhs);
        br_set_i64(&two, 2, 1);
        br_set_i64(&three, 3, 1);
        br_set_i64(&four, 4, 1);

        br_div(&t1, &alpha, &two);
        br_mul(&t2, &two, &alpha);
        br_div(&t2, &mu, &t2);
        br_mul(&a2, &alpha, &alpha);
        br_mul(&t3, &four, &a2);
        br_mul(&ev, &three, &g);
        br_div(&t3, &ev, &t3);

        br_add(&ev, &t1, &t2);
        br_add(&ev, &ev, &t3);

        if (!br_eq(&ev, &decl_ev) || !br_eq(&ev, &root_e_hi) || !br_eq(&m2_cap, &root_m2_hi)) {
            fprintf(stderr, "FAIL: variational bound mismatch\n");
            ok = false;
        }
        /* Check 3*g*m2_cap^2 + 2*mu*m2_cap > E_var */
        br_mul(&lhs, &m2_cap, &m2_cap);
        br_mul(&lhs, &lhs, &g);
        br_mul(&lhs, &lhs, &three);
        br_mul(&vir, &two, &mu);
        br_mul(&vir, &vir, &m2_cap);
        br_add(&lhs, &lhs, &vir);
        if (br_cmp(&lhs, &ev) <= 0) {
            fprintf(stderr, "FAIL: global virial cap not strictly > E_var\n");
            ok = false;
        }
        br_free(&t1); br_free(&t2); br_free(&t3);
        br_free(&two); br_free(&three); br_free(&four);
        br_free(&a2); br_free(&ev); br_free(&vir); br_free(&lhs);
    }
    br_free(&mu);
    br_free(&g);
    br_free(&alpha);
    br_free(&decl_ev);
    br_free(&m2_cap);
    br_free(&root_e_lo);
    br_free(&root_e_hi);
    br_free(&root_m2_lo);
    br_free(&root_m2_hi);
    return ok;
}

static bool verify_harmonic_null_file(const char *path, size_t *ho_pd_out, size_t *ho_excl_out, size_t *nege_out) {
    JVal *root = json_load_file(path);
    if (!root) return false;
    bool ok = true;
    int K_max = 0;
    if (!jval_to_int(jobj_get(root, "K_max"), &K_max) || K_max < 2 || K_max > 32) {
        fprintf(stderr, "FAIL: invalid K_max in %s\n", path);
        jval_free(root);
        return false;
    }

    BigRat one;
    br_init(&one);
    br_set_i64(&one, 1, 1);

    /* 1. Exact harmonic eigenstates strictly PD up to K_max */
    const JVal *eigs = jobj_get(root, "harmonic_eigenstates");
    if (!eigs || eigs->type != J_ARR || eigs->len == 0) {
        ok = false;
    } else {
        BigRat *m = (BigRat *)xmalloc((size_t)(K_max + 1) * sizeof(BigRat));
        for (int s = 0; s <= K_max; s++) br_init(&m[s]);
        BigRat E_q;
        br_init(&E_q);
        for (size_t i = 0; i < eigs->len && ok; i++) {
            if (!jval_to_rat(jobj_get(eigs->items[i], "E"), &E_q)) { ok = false; break; }
            moments_harmonic(&E_q, &one, K_max, m);
            if (!exact_hankel_is_psd(m, K_max, true)) {
                fprintf(stderr, "FAIL: harmonic eigenstate %zu failed exact PD\n", i);
                ok = false;
                break;
            }
            (*ho_pd_out)++;
        }
        br_free(&E_q);
        for (int s = 0; s <= K_max; s++) br_free(&m[s]);
        free(m);
    }

    /* 2. Harmonic off-eigenstate explicit witnesses */
    const JVal *excls = jobj_get(root, "harmonic_off_eigenstate_exclusions");
    if (ok && (!excls || excls->type != J_ARR || excls->len == 0)) {
        ok = false;
    } else if (ok) {
        BigRat E_q, qv, decl_qv;
        br_init(&E_q); br_init(&qv); br_init(&decl_qv);
        for (size_t i = 0; i < excls->len && ok; i++) {
            const JVal *rec = excls->items[i];
            int Kw = 0;
            if (!jval_to_rat(jobj_get(rec, "E"), &E_q) ||
                !jval_to_int(jobj_get(rec, "K_excluded"), &Kw) || Kw < 0 || Kw > 32 ||
                !jval_to_rat(jobj_get(rec, "witness_value"), &decl_qv)) {
                ok = false;
                break;
            }
            BigInt *v = jval_to_bi_vec(jobj_get(rec, "witness"), Kw + 1);
            if (!v) { ok = false; break; }
            BigRat *m = (BigRat *)xmalloc((size_t)(Kw + 1) * sizeof(BigRat));
            for (int s = 0; s <= Kw; s++) br_init(&m[s]);
            moments_harmonic(&E_q, &one, Kw, m);
            exact_quad_form_moments(m, v, Kw, &qv);
            if (qv.num.sign >= 0 || !br_eq(&qv, &decl_qv)) {
                fprintf(stderr, "FAIL: harmonic off-eigenstate witness %zu invalid\n", i);
                ok = false;
            } else {
                (*ho_excl_out)++;
            }
            for (int s = 0; s <= Kw; s++) br_free(&m[s]);
            free(m);
            free_bi_vec(v, Kw + 1);
        }
        br_free(&E_q); br_free(&qv); br_free(&decl_qv);
    }

    /* 3. Negative-energy global exclusions */
    const JVal *negs = jobj_get(root, "negative_energy_k2_exclusions");
    if (ok && (!negs || negs->type != J_ARR || negs->len == 0)) {
        ok = false;
    } else if (ok) {
        BigRat mu, g, E_q, m2_q, qv, decl_qv;
        br_init(&mu); br_init(&g); br_init(&E_q);
        br_init(&m2_q); br_init(&qv); br_init(&decl_qv);
        for (size_t i = 0; i < negs->len && ok; i++) {
            const JVal *rec = negs->items[i];
            const JVal *w_arr = jobj_get(rec, "witness");
            if (!w_arr || w_arr->type != J_ARR || w_arr->len == 0 || w_arr->len > 33u ||
                !jval_to_rat(jobj_get(rec, "mu"), &mu) ||
                !jval_to_rat(jobj_get(rec, "g"), &g) ||
                g.num.sign == 0 ||
                !jval_to_rat(jobj_get(rec, "E"), &E_q) ||
                !jval_to_rat(jobj_get(rec, "m2"), &m2_q) ||
                !jval_to_rat(jobj_get(rec, "witness_value"), &decl_qv)) {
                ok = false;
                break;
            }
            int Kw = (int)w_arr->len - 1;
            BigInt *v = jval_to_bi_vec(w_arr, Kw + 1);
            if (!v) { ok = false; break; }
            BigRat *m = (BigRat *)xmalloc((size_t)(Kw + 1) * sizeof(BigRat));
            for (int s = 0; s <= Kw; s++) br_init(&m[s]);
            moments_anharmonic(&E_q, &m2_q, &mu, &g, Kw, m);
            exact_quad_form_moments(m, v, Kw, &qv);
            if (qv.num.sign >= 0 || !br_eq(&qv, &decl_qv)) {
                fprintf(stderr, "FAIL: negative-E witness %zu invalid\n", i);
                ok = false;
            } else {
                (*nege_out)++;
            }
            for (int s = 0; s <= Kw; s++) br_free(&m[s]);
            free(m);
            free_bi_vec(v, Kw + 1);
        }
        br_free(&mu); br_free(&g); br_free(&E_q);
        br_free(&m2_q); br_free(&qv); br_free(&decl_qv);
    }

    br_free(&one);
    jval_free(root);
    return ok;
}

typedef struct {
    char *case_id;
    int K_max;
    CBox root;
    Poly *A;
    Poly *B;
    size_t expected_excl;
    size_t expected_surv;
    size_t seen_excl;
    size_t total_n;
    size_t box_idx;
    CBox *all_boxes;
    BigRat sum_area;
    BigRat root_area;
    bool initialized;
} ShardCaseState;

static void shard_case_free(ShardCaseState *st) {
    if (!st->initialized) return;
    free(st->case_id);
    if (st->all_boxes) {
        for (size_t i = 0; i < st->total_n; i++) cbox_free(&st->all_boxes[i]);
        free(st->all_boxes);
    }
    if (st->A) {
        for (int s = 0; s <= st->K_max; s++) poly_free(&st->A[s]);
        free(st->A);
    }
    if (st->B) {
        for (int s = 0; s <= st->K_max; s++) poly_free(&st->B[s]);
        free(st->B);
    }
    cbox_free(&st->root);
    br_free(&st->sum_area);
    br_free(&st->root_area);
    st->initialized = false;
}

static bool file_exists_iso(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (fp) {
        fclose(fp);
        return true;
    }
    return false;
}

static bool process_excluded_chunks(
    const JVal *shard_obj,
    ShardCaseState *states,
    size_t n_cases,
    const char *shard_path
) {
    const JVal *chunks = jobj_get(shard_obj, "excluded_chunks");
    if (!chunks || chunks->type != J_ARR) {
        fprintf(stderr, "FAIL: missing excluded_chunks array in %s\n", shard_path);
        return false;
    }
    BigRat b_area;
    br_init(&b_area);
    bool ok = true;
    for (size_t c_i = 0; c_i < chunks->len && ok; c_i++) {
        const JVal *chunk = chunks->items[c_i];
        if (!chunk || chunk->type != J_OBJ) {
            fprintf(stderr, "FAIL: malformed chunk %zu in %s\n", c_i, shard_path);
            ok = false;
            break;
        }
        const JVal *cid_v = jobj_get(chunk, "case_id");
        int start_idx = -1;
        const JVal *items = jobj_get(chunk, "excluded_certs");
        if (!cid_v || cid_v->type != J_STR || !cid_v->sval ||
            !jval_to_int(jobj_get(chunk, "start_index"), &start_idx) || start_idx < 0 ||
            !items || items->type != J_ARR || items->len == 0) {
            fprintf(stderr, "FAIL: invalid chunk header %zu in %s\n", c_i, shard_path);
            ok = false;
            break;
        }
        ShardCaseState *st = NULL;
        for (size_t k = 0; k < n_cases; k++) {
            if (strcmp(states[k].case_id, cid_v->sval) == 0) {
                st = &states[k];
                break;
            }
        }
        if (!st) {
            fprintf(stderr, "FAIL: unknown case_id %s in %s\n", cid_v->sval, shard_path);
            ok = false;
            break;
        }
        if ((size_t)start_idx != st->seen_excl) {
            fprintf(stderr, "FAIL: non-contiguous chunk start_index=%d != seen=%zu for %s\n",
                    start_idx, st->seen_excl, st->case_id);
            ok = false;
            break;
        }
        if (st->seen_excl + items->len > st->expected_excl) {
            fprintf(stderr, "FAIL: chunk overflows excluded_count for %s\n", st->case_id);
            ok = false;
            break;
        }
        for (size_t j = 0; j < items->len && ok; j++) {
            if (!verify_excluded_item(
                    items->items[j],
                    st->seen_excl,
                    st->K_max,
                    &st->root,
                    st->A,
                    st->B,
                    &st->all_boxes[st->box_idx],
                    &b_area)) {
                ok = false;
                break;
            }
            br_add(&st->sum_area, &st->sum_area, &b_area);
            st->box_idx++;
            st->seen_excl++;
        }
    }
    br_free(&b_area);
    return ok;
}

static bool verify_sharded_box_bundle(
    const char *dir,
    const char *bundle_id,
    size_t *cases_out,
    size_t *excl_out
) {
    size_t path_cap = strlen(dir) + strlen(bundle_id) + 32u;
    char *path = (char *)xmalloc(path_cap);

    /* Reject legacy monolithic file alongside sharded bundle */
    snprintf(path, path_cap, "%s/%s.json", dir, bundle_id);
    if (file_exists_iso(path)) {
        fprintf(stderr, "FAIL: unexpected monolithic file present: %s\n", path);
        free(path);
        return false;
    }

    snprintf(path, path_cap, "%s/%s_part00.json", dir, bundle_id);
    JVal *part0 = json_load_file(path);
    if (!part0) {
        free(path);
        return false;
    }

    const JVal *ora0 = jobj_get(part0, "oracle_class");
    const JVal *bid0 = jobj_get(part0, "bundle_id");
    int sidx0 = -1, shard_count = 0;
    const JVal *cases = jobj_get(part0, "cases");
    if (!ora0 || ora0->type != J_STR || strcmp(ora0->sval, "exact") != 0 ||
        !bid0 || bid0->type != J_STR || strcmp(bid0->sval, bundle_id) != 0 ||
        !jval_to_int(jobj_get(part0, "shard_index"), &sidx0) || sidx0 != 0 ||
        !jval_to_int(jobj_get(part0, "shard_count"), &shard_count) || shard_count < 1 || shard_count > 64 ||
        !cases || cases->type != J_ARR || cases->len == 0) {
        fprintf(stderr, "FAIL: invalid sharded bundle header in %s\n", path);
        jval_free(part0);
        free(path);
        return false;
    }

    size_t n_cases = cases->len;
    ShardCaseState *states = (ShardCaseState *)xcalloc(n_cases, sizeof(ShardCaseState));
    BigRat mu, g, b_area;
    br_init(&mu);
    br_init(&g);
    br_init(&b_area);
    bool ok = true;

    for (size_t i = 0; i < n_cases && ok; i++) {
        const JVal *cobj = cases->items[i];
        const JVal *cid_v = jobj_get(cobj, "case_id");
        const JVal *cert = jobj_get(cobj, "certificate");
        if (!cobj || cobj->type != J_OBJ ||
            !cid_v || cid_v->type != J_STR || !cid_v->sval || cid_v->sval[0] == '\0' ||
            !cert || cert->type != J_OBJ) {
            fprintf(stderr, "FAIL: malformed case %zu in %s\n", i, path);
            ok = false;
            break;
        }
        for (size_t prev = 0; prev < i; prev++) {
            if (strcmp(states[prev].case_id, cid_v->sval) == 0) {
                fprintf(stderr, "FAIL: duplicate case_id %s in %s\n", cid_v->sval, path);
                ok = false;
                break;
            }
        }
        if (!ok) break;

        int K_max = 0, ec = -1, sc = -1;
        const JVal *hdr_excl = jobj_get(cert, "excluded_certs");
        const JVal *surv_arr = jobj_get(cert, "surviving_boxes");
        ShardCaseState *st = &states[i];
        cbox_init(&st->root);
        br_init(&st->sum_area);
        br_init(&st->root_area);
        br_set_i64(&st->sum_area, 0, 1);
        size_t clen = strlen(cid_v->sval);
        st->case_id = (char *)xmalloc(clen + 1u);
        memcpy(st->case_id, cid_v->sval, clen + 1u);
        st->initialized = true;

        if (!jval_to_rat(jobj_get(cert, "mu"), &mu) ||
            !jval_to_rat(jobj_get(cert, "g"), &g) ||
            g.num.sign == 0 ||
            !jval_to_int(jobj_get(cert, "K_max"), &K_max) || K_max < 2 || K_max > 32 ||
            !parse_cbox(jobj_get(cert, "root_box"), &st->root) ||
            !hdr_excl || hdr_excl->type != J_ARR || hdr_excl->len != 0 ||
            !surv_arr || surv_arr->type != J_ARR ||
            !jval_to_int(jobj_get(cert, "excluded_count"), &ec) || ec < 0 ||
            !jval_to_int(jobj_get(cert, "surviving_count"), &sc) || sc < 0 || (size_t)sc != surv_arr->len ||
            !verify_global_bounds_block(cobj, cert)) {
            fprintf(stderr, "FAIL: invalid case header %s in %s\n", st->case_id, path);
            ok = false;
            break;
        }
        st->K_max = K_max;
        st->expected_excl = (size_t)ec;
        st->expected_surv = surv_arr->len;
        st->total_n = st->expected_excl + st->expected_surv;
        st->A = (Poly *)xmalloc((size_t)(K_max + 1) * sizeof(Poly));
        st->B = (Poly *)xmalloc((size_t)(K_max + 1) * sizeof(Poly));
        compile_moment_polys_anharmonic(&mu, &g, K_max, st->A, st->B);
        cbox_area(&st->root, &st->root_area);

        st->all_boxes = (CBox *)xmalloc((st->total_n ? st->total_n : 1u) * sizeof(CBox));
        for (size_t b = 0; b < st->total_n; b++) cbox_init(&st->all_boxes[b]);

        for (size_t j = 0; j < surv_arr->len && ok; j++) {
            if (!parse_cbox(surv_arr->items[j], &st->all_boxes[st->box_idx])) {
                fprintf(stderr, "FAIL: malformed surviving box %zu in %s\n", j, st->case_id);
                ok = false;
                break;
            }
            if (!cbox_inside(&st->all_boxes[st->box_idx], &st->root)) {
                fprintf(stderr, "FAIL: surviving box %zu escapes root_box in %s\n", j, st->case_id);
                ok = false;
                break;
            }
            cbox_area(&st->all_boxes[st->box_idx], &b_area);
            br_add(&st->sum_area, &st->sum_area, &b_area);
            st->box_idx++;
        }
    }

    if (ok) {
        ok = process_excluded_chunks(part0, states, n_cases, path);
    }
    jval_free(part0);

    for (int s = 1; s < shard_count && ok; s++) {
        snprintf(path, path_cap, "%s/%s_part%02d.json", dir, bundle_id, s);
        JVal *shard = json_load_file(path);
        if (!shard) {
            ok = false;
            break;
        }
        const JVal *ora = jobj_get(shard, "oracle_class");
        const JVal *bid = jobj_get(shard, "bundle_id");
        int sidx = -1, scnt = 0;
        if (!ora || ora->type != J_STR || strcmp(ora->sval, "exact") != 0 ||
            !bid || bid->type != J_STR || strcmp(bid->sval, bundle_id) != 0 ||
            !jval_to_int(jobj_get(shard, "shard_index"), &sidx) || sidx != s ||
            !jval_to_int(jobj_get(shard, "shard_count"), &scnt) || scnt != shard_count ||
            jobj_get(shard, "cases") != NULL) {
            fprintf(stderr, "FAIL: invalid shard metadata in %s\n", path);
            jval_free(shard);
            ok = false;
            break;
        }
        ok = process_excluded_chunks(shard, states, n_cases, path);
        jval_free(shard);
    }

    /* Fail closed if an extra trailing shard exists beyond shard_count */
    if (ok) {
        snprintf(path, path_cap, "%s/%s_part%02d.json", dir, bundle_id, shard_count);
        if (file_exists_iso(path)) {
            fprintf(stderr, "FAIL: unexpected trailing shard %s\n", path);
            ok = false;
        }
    }

    /* Verify exact count, exact area conservation, and pairwise non-overlap per case */
    for (size_t i = 0; i < n_cases && ok; i++) {
        ShardCaseState *st = &states[i];
        if (st->seen_excl != st->expected_excl || st->box_idx != st->total_n) {
            fprintf(stderr, "FAIL: excluded count mismatch for %s (seen=%zu, expected=%zu)\n",
                    st->case_id, st->seen_excl, st->expected_excl);
            ok = false;
            break;
        }
        if (!br_eq(&st->sum_area, &st->root_area)) {
            fprintf(stderr, "FAIL: exact partition area conservation violated for %s\n", st->case_id);
            ok = false;
            break;
        }
        for (size_t a = 0; a < st->total_n && ok; a++) {
            for (size_t b = a + 1u; b < st->total_n; b++) {
                if (cbox_interior_overlap(&st->all_boxes[a], &st->all_boxes[b])) {
                    fprintf(stderr, "FAIL: overlapping partition boxes (%zu, %zu) in %s\n", a, b, st->case_id);
                    ok = false;
                    break;
                }
            }
        }
        if (ok) {
            (*cases_out)++;
            (*excl_out) += st->expected_excl;
        }
    }

    for (size_t i = 0; i < n_cases; i++) shard_case_free(&states[i]);
    free(states);
    br_free(&mu);
    br_free(&g);
    br_free(&b_area);
    free(path);
    return ok;
}

static bool verify_wilkinson_smoking_guns(const char *path, size_t *sg_out) {
    JVal *root = json_load_file(path);
    if (!root) return false;
    const char *sections[2] = { "anharmonic_g1_frontier", "double_well_mu-5_frontier" };
    bool ok = true;
    BigRat mu, g, E_q, m2_q, qv, decl_qv;
    br_init(&mu); br_init(&g); br_init(&E_q);
    br_init(&m2_q); br_init(&qv); br_init(&decl_qv);

    for (int s_i = 0; s_i < 2 && ok; s_i++) {
        const JVal *sec = jobj_get(root, sections[s_i]);
        if (!sec || sec->type != J_OBJ) { ok = false; break; }
        const JVal *guns = jobj_get(sec, "smoking_guns");
        if (!guns || guns->type != J_OBJ) { ok = false; break; }
        for (size_t k = 0; k < guns->len && ok; k++) {
            const JVal *rec = guns->members[k].val;
            if (!rec || rec->type == J_NULL) continue;
            if (rec->type != J_OBJ) { ok = false; break; }
            int Kg = 0;
            const JVal *is_psd_v = jobj_get(rec, "exact_is_psd");
            if (!is_psd_v || is_psd_v->type != J_BOOL ||
                !jval_to_rat(jobj_get(rec, "mu"), &mu) ||
                !jval_to_rat(jobj_get(rec, "g"), &g) ||
                !jval_to_int(jobj_get(rec, "K"), &Kg) || Kg < 2 || Kg > 32 ||
                !jval_to_rat(jobj_get(rec, "E"), &E_q) ||
                !jval_to_rat(jobj_get(rec, "m2"), &m2_q)) {
                ok = false;
                break;
            }
            BigRat *m = (BigRat *)xmalloc((size_t)(Kg + 1) * sizeof(BigRat));
            for (int t = 0; t <= Kg; t++) br_init(&m[t]);
            moments_anharmonic(&E_q, &m2_q, &mu, &g, Kg, m);
            if (is_psd_v->bval) {
                if (!exact_hankel_is_psd(m, Kg, false)) {
                    fprintf(stderr, "FAIL: smoking gun %s not exact PSD\n", guns->members[k].key);
                    ok = false;
                }
            } else {
                if (!jval_to_rat(jobj_get(rec, "exact_witness_value"), &decl_qv)) {
                    ok = false;
                } else {
                    BigInt *v = jval_to_bi_vec(jobj_get(rec, "exact_witness"), Kg + 1);
                    if (!v) {
                        ok = false;
                    } else {
                        exact_quad_form_moments(m, v, Kg, &qv);
                        if (qv.num.sign >= 0 || !br_eq(&qv, &decl_qv)) {
                            fprintf(stderr, "FAIL: smoking gun %s witness invalid\n", guns->members[k].key);
                            ok = false;
                        }
                        free_bi_vec(v, Kg + 1);
                    }
                }
            }
            for (int t = 0; t <= Kg; t++) br_free(&m[t]);
            free(m);
            if (ok) (*sg_out)++;
        }
    }

    br_free(&mu); br_free(&g); br_free(&E_q);
    br_free(&m2_q); br_free(&qv); br_free(&decl_qv);
    jval_free(root);
    return ok;
}

static bool run_selftest(void) {
    bool ok = true;
    BigRat a, b, c, expect, one, E;
    br_init(&a); br_init(&b); br_init(&c); br_init(&expect);
    br_init(&one); br_init(&E);
    BigRat m[13];
    for (int i = 0; i <= 12; i++) br_init(&m[i]);
    Poly A[3], B[3];
    bool polys_init = false;
    BigInt v[3];
    for (int i = 0; i < 3; i++) bi_init(&v[i]);
    BigRat e_lo, e_hi, m_lo, m_hi, q_up, q_cen;
    br_init(&e_lo); br_init(&e_hi); br_init(&m_lo); br_init(&m_hi); br_init(&q_up); br_init(&q_cen);

    /* 1. BigInt/BigRat arithmetic + GCD */
    if (!br_parse_str(&a, "123456789012345678901234567890/3") ||
        !br_parse_str(&b, "41152263004115226300411522630") ||
        !br_eq(&a, &b)) {
        fprintf(stderr, "SELFTEST FAIL: BigRat GCD reduction\n");
        ok = false;
        goto cleanup;
    }

    /* 2. Exact harmonic oscillator E_0=1, E_1=3, E_2=5 PD at K=12, E=2 excluded at K=6 */
    br_set_i64(&one, 1, 1);
    for (int n = 0; n <= 4; n++) {
        br_set_i64(&E, 2 * n + 1, 1);
        moments_harmonic(&E, &one, 12, m);
        if (!exact_hankel_is_psd(m, 12, true)) {
            fprintf(stderr, "SELFTEST FAIL: harmonic eigenstate n=%d\n", n);
            ok = false;
            goto cleanup;
        }
    }
    br_set_i64(&E, 2, 1);
    moments_harmonic(&E, &one, 6, m);
    if (exact_hankel_is_psd(m, 6, false)) {
        fprintf(stderr, "SELFTEST FAIL: E=2 should be infeasible at K=6\n");
        ok = false;
        goto cleanup;
    }

    /* 3. Exact box upper bound soundness on negative-E region [-2, -1/2] x [0, 1] at K=2 */
    compile_moment_polys_anharmonic(&one, &one, 2, A, B);
    polys_init = true;
    bi_set_i64(&v[0], 0); bi_set_i64(&v[1], 0); bi_set_i64(&v[2], 1); /* m_4 = (E - 2*m2)/3 < 0 for E<0, m2>=0 */
    br_set_i64(&e_lo, -2, 1); br_set_i64(&e_hi, -1, 2);
    br_set_i64(&m_lo, 0, 1);  br_set_i64(&m_hi, 1, 1);
    box_upper_bound_anharmonic(v, 2, &e_lo, &e_hi, &m_lo, &m_hi, A, B, &q_up, &q_cen);
    br_set_i64(&expect, -1, 6);
    if (q_up.num.sign >= 0 || !br_eq(&q_up, &expect)) {
        fprintf(stderr, "SELFTEST FAIL: box_upper_bound negative-E mismatch\n");
        ok = false;
        goto cleanup;
    }

    printf("QBOOTSTRAP_C11_SELFTEST_OK\n");

cleanup:
    if (polys_init) {
        for (int i = 0; i < 3; i++) { poly_free(&A[i]); poly_free(&B[i]); }
    }
    for (int i = 0; i < 3; i++) bi_free(&v[i]);
    for (int i = 0; i <= 12; i++) br_free(&m[i]);
    br_free(&a); br_free(&b); br_free(&c); br_free(&expect);
    br_free(&one); br_free(&E);
    br_free(&e_lo); br_free(&e_hi); br_free(&m_lo); br_free(&m_hi);
    br_free(&q_up); br_free(&q_cen);
    return ok;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest() ? 0 : 1;
    }
    if (argc == 3 && strcmp(argv[1], "--verify-region") == 0) {
        JVal *root = json_load_file(argv[2]);
        if (!root) return 1;
        size_t excl = 0;
        const JVal *cert = jobj_get(root, "certificate");
        bool ok = cert ? (verify_single_region_cert(cert, &excl) && verify_global_bounds_block(root, cert))
                       : verify_single_region_cert(root, &excl);
        jval_free(root);
        if (!ok) return 1;
        printf("C11_REGION_VERIFY_PASS (excluded_boxes=%zu)\n", excl);
        return 0;
    }
    if (argc == 3 && strcmp(argv[1], "--verify-dir") == 0) {
        const char *dir = argv[2];
        size_t dlen = strlen(dir);
        char *p = (char *)xmalloc(dlen + 64u);
        size_t ho_pd = 0, ho_excl = 0, nege = 0, cases = 0, excl = 0, sg = 0;

        snprintf(p, dlen + 64u, "%s/harmonic_null_certs.json", dir);
        if (!verify_harmonic_null_file(p, &ho_pd, &ho_excl, &nege)) { free(p); return 1; }

        if (!verify_sharded_box_bundle(dir, "anharmonic_box_certs", &cases, &excl)) { free(p); return 1; }

        if (!verify_sharded_box_bundle(dir, "double_well_box_certs", &cases, &excl)) { free(p); return 1; }

        snprintf(p, dlen + 64u, "%s/wilkinson_tube_audit.json", dir);
        if (!verify_wilkinson_smoking_guns(p, &sg)) { free(p); return 1; }

        free(p);
        printf(
            "C11_FULL_VERIFY_PASS (ho_pd=%zu, ho_excl=%zu, negE=%zu, cases=%zu, excluded_boxes=%zu, smoking_guns=%zu)\n",
            ho_pd, ho_excl, nege, cases, excl, sg
        );
        return 0;
    }
    fprintf(stderr, "Usage:\n  %s --selftest\n  %s --verify-dir <results_dir>\n  %s --verify-region <cert.json>\n",
            argv[0], argv[0], argv[0]);
    return 2;
}
