/*
 * Zero-float ISO C11 independent exact verifier for the Yang-Mills &
 * Orthogonal-Polynomial Quantum Bootstrap study.
 *
 * Strictly ISO C11 (-std=c11 -O2 -Wall -Wextra -Werror), zero -lm,
 * zero floating-point types or literals, zero assert() macros.
 *
 * Implements:
 *   - Arbitrary-precision signed integer arithmetic (base 2^32, Knuth Alg D,
 *     binary Stein GCD, exact integer square root)
 *   - Exact reduced rational arithmetic (BigRat)
 *   - Zero-float recursive-descent JSON parser (numeric non-exact tokens
 *     stored purely as raw strings)
 *   - 1D anharmonic moments, Hankel, Hermite (none/dyadic/isqrt), Chebyshev,
 *     Legendre congruences, global-LCM Bareiss, graded-diagonal Bareiss
 *   - 1D & 2D real Weyl algebra, D4 symmetry reduction, sparse reversed RREF,
 *     exact Borwein-Wolkowicz diagonal facial reduction, exact triangular
 *     congruence, exact rational LDL^T, and zero-sqrt dyadic Hermite RR
 *   - 2D D4 tensor-product orthogonal congruence invariance replay
 */

#include <ctype.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ========================================================================= */
/* Error Handling                                                            */
/* ========================================================================= */

static void die(const char *msg) {
    fprintf(stderr, "ERROR: %s\n", msg);
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) die("Out of memory");
    return p;
}

static void *xcalloc(size_t nmemb, size_t sz) {
    void *p = calloc(nmemb ? nmemb : 1, sz ? sz : 1);
    if (!p) die("Out of memory");
    return p;
}

static void *xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n ? n : 1);
    if (!p) die("Out of memory");
    return p;
}

static char *xstrdup(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = (char *)xmalloc(n);
    memcpy(p, s, n);
    return p;
}

/* ========================================================================= */
/* Arbitrary-Precision Signed Integer (BigInt, base 2^32)                    */
/* ========================================================================= */

typedef struct {
    int sign;       /* 0 if zero, +1 if positive, -1 if negative */
    size_t len;     /* number of active limbs (0 iff sign == 0) */
    size_t cap;     /* allocated capacity */
    uint32_t *d;    /* little-endian limbs */
} BigInt;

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

static void bi_reserve(BigInt *a, size_t n) {
    if (n > a->cap) {
        size_t nc = a->cap ? a->cap * 2 : 4;
        while (nc < n) nc *= 2;
        a->d = (uint32_t *)xrealloc(a->d, nc * sizeof(uint32_t));
        a->cap = nc;
    }
}

static void bi_trim(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) a->len--;
    if (a->len == 0) a->sign = 0;
}

static void bi_set_zero(BigInt *a) {
    a->sign = 0;
    a->len = 0;
}

static void bi_set_u64(BigInt *a, uint64_t v) {
    if (v == 0) {
        bi_set_zero(a);
        return;
    }
    bi_reserve(a, 2);
    a->sign = 1;
    a->d[0] = (uint32_t)(v & 0xFFFFFFFFu);
    if (v >> 32) {
        a->d[1] = (uint32_t)(v >> 32);
        a->len = 2;
    } else {
        a->len = 1;
    }
}

static void bi_set_i64(BigInt *a, int64_t v) {
    if (v == 0) {
        bi_set_zero(a);
        return;
    }
    uint64_t uv = (v < 0) ? (uint64_t)(-(v + 1)) + 1ULL : (uint64_t)v;
    bi_set_u64(a, uv);
    a->sign = (v < 0) ? -1 : 1;
}

static void bi_copy(BigInt *dst, const BigInt *src) {
    if (dst == src) return;
    if (src->len == 0) {
        bi_set_zero(dst);
        return;
    }
    bi_reserve(dst, src->len);
    memcpy(dst->d, src->d, src->len * sizeof(uint32_t));
    dst->len = src->len;
    dst->sign = src->sign;
}

static void bi_swap(BigInt *a, BigInt *b) {
    BigInt t = *a;
    *a = *b;
    *b = t;
}

static bool bi_is_zero(const BigInt *a) { return a->sign == 0; }

static bool bi_is_one(const BigInt *a) {
    return a->sign == 1 && a->len == 1 && a->d[0] == 1;
}

static void bi_neg(BigInt *a) {
    if (a->sign != 0) a->sign = -a->sign;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (size_t i = a->len; i > 0; i--) {
        uint32_t av = a->d[i - 1], bv = b->d[i - 1];
        if (av != bv) return (av < bv) ? -1 : 1;
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = bi_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

static size_t bi_bitlen(const BigInt *a) {
    if (a->len == 0) return 0;
    uint32_t top = a->d[a->len - 1];
    size_t bits = (a->len - 1) * 32;
    while (top) {
        bits++;
        top >>= 1;
    }
    return bits;
}

static void bi_add_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    size_t n = (a->len > b->len) ? a->len : b->len;
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, n + 1);
    uint64_t carry = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t av = (i < a->len) ? a->d[i] : 0;
        uint64_t bv = (i < b->len) ? b->d[i] : 0;
        uint64_t s = av + bv + carry;
        res.d[i] = (uint32_t)(s & 0xFFFFFFFFu);
        carry = s >> 32;
    }
    if (carry) {
        res.d[n] = (uint32_t)carry;
        res.len = n + 1;
    } else {
        res.len = n;
    }
    res.sign = (res.len > 0) ? 1 : 0;
    bi_trim(&res);
    bi_free(out);
    *out = res;
}

/* Assumes |a| >= |b| */
static void bi_sub_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, a->len);
    int64_t borrow = 0;
    for (size_t i = 0; i < a->len; i++) {
        int64_t av = (int64_t)a->d[i];
        int64_t bv = (i < b->len) ? (int64_t)b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += ((int64_t)1 << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        res.d[i] = (uint32_t)diff;
    }
    res.len = a->len;
    res.sign = 1;
    bi_trim(&res);
    bi_free(out);
    *out = res;
}

static void bi_add(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) { bi_copy(out, b); return; }
    if (b->sign == 0) { bi_copy(out, a); return; }
    if (a->sign == b->sign) {
        int sg = a->sign;
        bi_add_abs(out, a, b);
        if (out->len > 0) out->sign = sg;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_set_zero(out);
        } else if (c > 0) {
            int sg = a->sign;
            bi_sub_abs(out, a, b);
            out->sign = sg;
        } else {
            int sg = b->sign;
            bi_sub_abs(out, b, a);
            out->sign = sg;
        }
    }
}

static void bi_sub(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt nb;
    bi_init(&nb);
    bi_copy(&nb, b);
    bi_neg(&nb);
    bi_add(out, a, &nb);
    bi_free(&nb);
}

static void bi_mul(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_set_zero(out);
        return;
    }
    size_t n = a->len + b->len;
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, n);
    memset(res.d, 0, n * sizeof(uint32_t));
    for (size_t i = 0; i < a->len; i++) {
        uint64_t av = a->d[i];
        uint64_t carry = 0;
        for (size_t j = 0; j < b->len; j++) {
            uint64_t cur = (uint64_t)res.d[i + j] + av * (uint64_t)b->d[j] + carry;
            res.d[i + j] = (uint32_t)(cur & 0xFFFFFFFFu);
            carry = cur >> 32;
        }
        res.d[i + b->len] = (uint32_t)carry;
    }
    res.len = n;
    res.sign = a->sign * b->sign;
    bi_trim(&res);
    bi_free(out);
    *out = res;
}

static void bi_mul_u32(BigInt *a, uint32_t m) {
    if (a->sign == 0 || m == 0) {
        bi_set_zero(a);
        return;
    }
    if (m == 1) return;
    bi_reserve(a, a->len + 1);
    uint64_t carry = 0;
    for (size_t i = 0; i < a->len; i++) {
        uint64_t cur = (uint64_t)a->d[i] * (uint64_t)m + carry;
        a->d[i] = (uint32_t)(cur & 0xFFFFFFFFu);
        carry = cur >> 32;
    }
    if (carry) a->d[a->len++] = (uint32_t)carry;
}

static void bi_add_u32_abs(BigInt *a, uint32_t v) {
    if (v == 0) return;
    if (a->sign == 0) {
        bi_set_u64(a, v);
        return;
    }
    bi_reserve(a, a->len + 1);
    uint64_t carry = v;
    for (size_t i = 0; i < a->len && carry; i++) {
        uint64_t s = (uint64_t)a->d[i] + carry;
        a->d[i] = (uint32_t)(s & 0xFFFFFFFFu);
        carry = s >> 32;
    }
    if (carry) a->d[a->len++] = (uint32_t)carry;
}

static uint32_t bi_divmod_u32(BigInt *q_out, const BigInt *a, uint32_t d) {
    if (d == 0) die("Division by zero (u32)");
    if (a->sign == 0) {
        if (q_out) bi_set_zero(q_out);
        return 0;
    }
    BigInt q;
    bi_init(&q);
    if (q_out) {
        bi_reserve(&q, a->len);
        q.len = a->len;
        q.sign = a->sign;
    }
    uint64_t rem = 0;
    for (size_t i = a->len; i > 0; i--) {
        uint64_t cur = (rem << 32) | (uint64_t)a->d[i - 1];
        uint32_t qd = (uint32_t)(cur / d);
        rem = cur % d;
        if (q_out) q.d[i - 1] = qd;
    }
    if (q_out) {
        bi_trim(&q);
        bi_free(q_out);
        *q_out = q;
    }
    return (uint32_t)rem;
}

static void bi_shl(BigInt *out, const BigInt *a, size_t bits) {
    if (a->sign == 0 || bits == 0) {
        bi_copy(out, a);
        return;
    }
    size_t wshift = bits / 32;
    size_t bshift = bits % 32;
    size_t n = a->len + wshift + 1;
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, n);
    memset(res.d, 0, n * sizeof(uint32_t));
    if (bshift == 0) {
        for (size_t i = 0; i < a->len; i++) res.d[i + wshift] = a->d[i];
    } else {
        uint32_t carry = 0;
        for (size_t i = 0; i < a->len; i++) {
            uint32_t v = a->d[i];
            res.d[i + wshift] = (v << bshift) | carry;
            carry = v >> (32 - bshift);
        }
        res.d[a->len + wshift] = carry;
    }
    res.len = n;
    res.sign = a->sign;
    bi_trim(&res);
    bi_free(out);
    *out = res;
}

static void bi_shr(BigInt *out, const BigInt *a, size_t bits) {
    if (a->sign == 0 || bits == 0) {
        bi_copy(out, a);
        return;
    }
    size_t wshift = bits / 32;
    size_t bshift = bits % 32;
    if (wshift >= a->len) {
        bi_set_zero(out);
        return;
    }
    size_t n = a->len - wshift;
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, n);
    if (bshift == 0) {
        for (size_t i = 0; i < n; i++) res.d[i] = a->d[i + wshift];
    } else {
        for (size_t i = 0; i < n; i++) {
            uint32_t lo = a->d[i + wshift] >> bshift;
            uint32_t hi = (i + wshift + 1 < a->len) ? (a->d[i + wshift + 1] << (32 - bshift)) : 0;
            res.d[i] = lo | hi;
        }
    }
    res.len = n;
    res.sign = a->sign;
    bi_trim(&res);
    bi_free(out);
    *out = res;
}

/* Knuth Algorithm D for |a| = q * |b| + r (unsigned magnitude division) */
static void bi_divmod_abs(BigInt *q_out, BigInt *r_out, const BigInt *a, const BigInt *b) {
    if (b->sign == 0) die("BigInt division by zero");
    int c = bi_cmp_abs(a, b);
    if (c < 0) {
        if (q_out) bi_set_zero(q_out);
        if (r_out) {
            bi_copy(r_out, a);
            if (r_out->sign < 0) r_out->sign = 1;
        }
        return;
    }
    if (c == 0) {
        if (q_out) bi_set_u64(q_out, 1);
        if (r_out) bi_set_zero(r_out);
        return;
    }
    if (b->len == 1) {
        BigInt q;
        bi_init(&q);
        uint32_t rem = bi_divmod_u32(q_out ? &q : NULL, a, b->d[0]);
        if (q_out) {
            if (q.sign < 0) q.sign = 1;
            bi_free(q_out);
            *q_out = q;
        } else {
            bi_free(&q);
        }
        if (r_out) bi_set_u64(r_out, rem);
        return;
    }

    size_t n = b->len;
    size_t m = a->len - n;
    uint32_t top = b->d[n - 1];
    size_t shift = 0;
    while ((top & 0x80000000u) == 0) {
        top <<= 1;
        shift++;
    }

    BigInt un, vn;
    bi_init(&un);
    bi_init(&vn);
    bi_shl(&un, a, shift);
    bi_shl(&vn, b, shift);
    un.sign = 1;
    vn.sign = 1;
    bi_reserve(&un, a->len + 1);
    while (un.len <= a->len) un.d[un.len++] = 0;

    BigInt q;
    bi_init(&q);
    bi_reserve(&q, m + 1);
    memset(q.d, 0, (m + 1) * sizeof(uint32_t));
    q.len = m + 1;
    q.sign = 1;

    uint64_t base = ((uint64_t)1 << 32);
    uint64_t vn1 = vn.d[n - 1];
    uint64_t vn2 = vn.d[n - 2];

    for (size_t j = m + 1; j > 0; j--) {
        size_t idx = j - 1;
        uint64_t num = ((uint64_t)un.d[idx + n] << 32) | (uint64_t)un.d[idx + n - 1];
        uint64_t qhat = num / vn1;
        uint64_t rhat = num % vn1;
        while (qhat >= base || qhat * vn2 > base * rhat + (uint64_t)un.d[idx + n - 2]) {
            qhat--;
            rhat += vn1;
            if (rhat >= base) break;
        }
        /* Multiply and subtract: un[idx..idx+n] -= qhat * vn[0..n-1] */
        int64_t k = 0;
        for (size_t i = 0; i < n; i++) {
            uint64_t p = qhat * (uint64_t)vn.d[i];
            int64_t t = (int64_t)un.d[idx + i] - k - (int64_t)(p & 0xFFFFFFFFu);
            un.d[idx + i] = (uint32_t)t;
            k = (int64_t)(p >> 32) - (t >> 32);
        }
        int64_t t = (int64_t)un.d[idx + n] - k;
        un.d[idx + n] = (uint32_t)t;

        q.d[idx] = (uint32_t)qhat;
        if (t < 0) {
            /* Add back */
            q.d[idx]--;
            uint64_t carry = 0;
            for (size_t i = 0; i < n; i++) {
                uint64_t s = (uint64_t)un.d[idx + i] + (uint64_t)vn.d[i] + carry;
                un.d[idx + i] = (uint32_t)(s & 0xFFFFFFFFu);
                carry = s >> 32;
            }
            un.d[idx + n] = (uint32_t)((uint64_t)un.d[idx + n] + carry);
        }
    }

    bi_trim(&q);
    if (q_out) {
        bi_free(q_out);
        *q_out = q;
    } else {
        bi_free(&q);
    }
    if (r_out) {
        un.len = n;
        bi_trim(&un);
        bi_shr(r_out, &un, shift);
    }
    bi_free(&un);
    bi_free(&vn);
}

/* Truncating signed divmod: a = q*b + r with sign(r) == sign(a) or r == 0 */
static void bi_divmod_trunc(BigInt *q_out, BigInt *r_out, const BigInt *a, const BigInt *b) {
    if (b->sign == 0) die("Division by zero");
    int sa = a->sign;
    int sb = b->sign;
    bi_divmod_abs(q_out, r_out, a, b);
    if (q_out && q_out->sign != 0) q_out->sign = sa * sb;
    if (r_out && r_out->sign != 0) r_out->sign = sa;
}

/* Exact division: dies if remainder != 0 */
static void bi_div_exact(BigInt *q_out, const BigInt *a, const BigInt *b) {
    BigInt rem;
    bi_init(&rem);
    bi_divmod_trunc(q_out, &rem, a, b);
    if (!bi_is_zero(&rem)) die("Exact divisibility invariant violated");
    bi_free(&rem);
}

static size_t bi_ctz(const BigInt *a) {
    if (a->len == 0) return 0;
    size_t z = 0;
    for (size_t i = 0; i < a->len; i++) {
        uint32_t w = a->d[i];
        if (w == 0) {
            z += 32;
        } else {
            while ((w & 1u) == 0) {
                z++;
                w >>= 1;
            }
            break;
        }
    }
    return z;
}

/* Binary Stein GCD (returns non-negative gcd(|a|, |b|)) */
static void bi_gcd(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) {
        bi_copy(out, b);
        if (out->sign < 0) out->sign = 1;
        return;
    }
    if (b->sign == 0) {
        bi_copy(out, a);
        if (out->sign < 0) out->sign = 1;
        return;
    }
    BigInt u, v;
    bi_init(&u);
    bi_init(&v);
    bi_copy(&u, a); u.sign = 1;
    bi_copy(&v, b); v.sign = 1;
    size_t su = bi_ctz(&u);
    size_t sv = bi_ctz(&v);
    size_t shift = (su < sv) ? su : sv;
    bi_shr(&u, &u, su);
    bi_shr(&v, &v, sv);
    while (!bi_is_zero(&v)) {
        size_t tz = bi_ctz(&v);
        if (tz) bi_shr(&v, &v, tz);
        if (bi_cmp_abs(&u, &v) > 0) bi_swap(&u, &v);
        bi_sub_abs(&v, &v, &u);
    }
    bi_shl(out, &u, shift);
    bi_free(&u);
    bi_free(&v);
}

static void bi_lcm(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_set_zero(out);
        return;
    }
    BigInt g, q, abs_a, abs_b;
    bi_init(&g); bi_init(&q); bi_init(&abs_a); bi_init(&abs_b);
    bi_copy(&abs_a, a); abs_a.sign = 1;
    bi_copy(&abs_b, b); abs_b.sign = 1;
    bi_gcd(&g, &abs_a, &abs_b);
    bi_div_exact(&q, &abs_a, &g);
    bi_mul(out, &q, &abs_b);
    bi_free(&g); bi_free(&q); bi_free(&abs_a); bi_free(&abs_b);
}

static void bi_isqrt(BigInt *out, const BigInt *n) {
    if (n->sign < 0) die("Negative isqrt");
    if (n->sign == 0) {
        bi_set_zero(out);
        return;
    }
    size_t bits = bi_bitlen(n);
    BigInt x, y, q, s, one;
    bi_init(&x); bi_init(&y); bi_init(&q); bi_init(&s); bi_init(&one);
    bi_set_u64(&one, 1);
    bi_shl(&x, &one, (bits + 1) / 2);
    for (;;) {
        bi_divmod_abs(&q, NULL, n, &x);
        bi_add(&s, &x, &q);
        bi_shr(&y, &s, 1);
        if (bi_cmp(&y, &x) >= 0) break;
        bi_copy(&x, &y);
    }
    bi_copy(out, &x);
    bi_free(&x); bi_free(&y); bi_free(&q); bi_free(&s); bi_free(&one);
}

static void bi_parse_dec(BigInt *out, const char *s) {
    bi_set_zero(out);
    if (!s || !*s) die("Empty integer string");
    int sign = 1;
    if (*s == '-') { sign = -1; s++; }
    else if (*s == '+') { s++; }
    if (!isdigit((unsigned char)*s)) die("Invalid integer literal");
    while (*s) {
        if (!isdigit((unsigned char)*s)) die("Invalid character in integer literal");
        bi_mul_u32(out, 10);
        bi_add_u32_abs(out, (uint32_t)(*s - '0'));
        s++;
    }
    if (out->len > 0) out->sign = sign;
}

/* ========================================================================= */
/* Exact Rational Arithmetic (BigRat)                                        */
/* ========================================================================= */

typedef struct {
    BigInt num;
    BigInt den;
} BigRat;

static void br_init(BigRat *r) {
    bi_init(&r->num);
    bi_init(&r->den);
    bi_set_u64(&r->den, 1);
}

static void br_free(BigRat *r) {
    bi_free(&r->num);
    bi_free(&r->den);
}

static void br_normalize(BigRat *r) {
    if (r->den.sign == 0) die("Zero denominator in BigRat");
    if (r->num.sign == 0) {
        bi_set_u64(&r->den, 1);
        return;
    }
    if (r->den.sign < 0) {
        bi_neg(&r->num);
        bi_neg(&r->den);
    }
    if (bi_is_one(&r->den)) return;
    BigInt g;
    bi_init(&g);
    bi_gcd(&g, &r->num, &r->den);
    if (!bi_is_one(&g)) {
        BigInt qn, qd;
        bi_init(&qn); bi_init(&qd);
        bi_div_exact(&qn, &r->num, &g);
        bi_div_exact(&qd, &r->den, &g);
        bi_free(&r->num); r->num = qn;
        bi_free(&r->den); r->den = qd;
    }
    bi_free(&g);
}

static void br_set_i64(BigRat *r, int64_t n, int64_t d) {
    if (d == 0) die("Zero denominator");
    bi_set_i64(&r->num, n);
    bi_set_i64(&r->den, d);
    br_normalize(r);
}

static void br_copy(BigRat *dst, const BigRat *src) {
    if (dst == src) return;
    bi_copy(&dst->num, &src->num);
    bi_copy(&dst->den, &src->den);
}

static bool br_is_zero(const BigRat *r) { return r->num.sign == 0; }
static int br_sign(const BigRat *r) { return r->num.sign; }

static bool br_eq(const BigRat *a, const BigRat *b) {
    return bi_cmp(&a->num, &b->num) == 0 && bi_cmp(&a->den, &b->den) == 0;
}

static int br_cmp(const BigRat *a, const BigRat *b) {
    if (a->num.sign != b->num.sign) return (a->num.sign < b->num.sign) ? -1 : 1;
    if (a->num.sign == 0) return 0;
    BigInt lhs, rhs;
    bi_init(&lhs); bi_init(&rhs);
    bi_mul(&lhs, &a->num, &b->den);
    bi_mul(&rhs, &b->num, &a->den);
    int c = bi_cmp(&lhs, &rhs);
    bi_free(&lhs); bi_free(&rhs);
    return c;
}

static void br_add(BigRat *out, const BigRat *a, const BigRat *b) {
    if (br_is_zero(a)) { br_copy(out, b); return; }
    if (br_is_zero(b)) { br_copy(out, a); return; }
    BigRat res;
    br_init(&res);
    if (bi_cmp(&a->den, &b->den) == 0) {
        bi_add(&res.num, &a->num, &b->num);
        bi_copy(&res.den, &a->den);
    } else {
        BigInt g, da, db, t1, t2;
        bi_init(&g); bi_init(&da); bi_init(&db); bi_init(&t1); bi_init(&t2);
        bi_gcd(&g, &a->den, &b->den);
        bi_div_exact(&da, &a->den, &g);
        bi_div_exact(&db, &b->den, &g);
        bi_mul(&t1, &a->num, &db);
        bi_mul(&t2, &b->num, &da);
        bi_add(&res.num, &t1, &t2);
        bi_mul(&res.den, &da, &b->den);
        bi_free(&g); bi_free(&da); bi_free(&db); bi_free(&t1); bi_free(&t2);
    }
    br_normalize(&res);
    br_free(out);
    *out = res;
}

static void br_sub(BigRat *out, const BigRat *a, const BigRat *b) {
    BigRat nb;
    br_init(&nb);
    br_copy(&nb, b);
    bi_neg(&nb.num);
    br_add(out, a, &nb);
    br_free(&nb);
}

static void br_mul(BigRat *out, const BigRat *a, const BigRat *b) {
    if (br_is_zero(a) || br_is_zero(b)) {
        br_set_i64(out, 0, 1);
        return;
    }
    BigInt g1, g2, na, nb, da, db;
    bi_init(&g1); bi_init(&g2); bi_init(&na); bi_init(&nb); bi_init(&da); bi_init(&db);
    bi_gcd(&g1, &a->num, &b->den);
    bi_gcd(&g2, &b->num, &a->den);
    bi_div_exact(&na, &a->num, &g1);
    bi_div_exact(&db, &b->den, &g1);
    bi_div_exact(&nb, &b->num, &g2);
    bi_div_exact(&da, &a->den, &g2);
    BigRat res;
    br_init(&res);
    bi_mul(&res.num, &na, &nb);
    bi_mul(&res.den, &da, &db);
    bi_free(&g1); bi_free(&g2); bi_free(&na); bi_free(&nb); bi_free(&da); bi_free(&db);
    br_normalize(&res);
    br_free(out);
    *out = res;
}

static void br_div(BigRat *out, const BigRat *a, const BigRat *b) {
    if (br_is_zero(b)) die("BigRat division by zero");
    BigRat inv;
    br_init(&inv);
    bi_copy(&inv.num, &b->den);
    bi_copy(&inv.den, &b->num);
    if (inv.den.sign < 0) {
        bi_neg(&inv.num);
        bi_neg(&inv.den);
    }
    br_mul(out, a, &inv);
    br_free(&inv);
}

static void br_parse_str(BigRat *out, const char *s) {
    if (!s || !*s) die("Empty rational string");
    for (const char *p = s; *p; p++) {
        if (*p == '.' || *p == 'e' || *p == 'E') {
            die("Decimal or scientific literal forbidden in exact certificate");
        }
    }
    const char *sl = strchr(s, '/');
    if (!sl) {
        bi_parse_dec(&out->num, s);
        bi_set_u64(&out->den, 1);
        return;
    }
    if (strchr(sl + 1, '/') != NULL) die("Malformed rational string (multiple slashes)");
    size_t nlen = (size_t)(sl - s);
    char *nbuf = (char *)xmalloc(nlen + 1);
    memcpy(nbuf, s, nlen);
    nbuf[nlen] = '\0';
    bi_parse_dec(&out->num, nbuf);
    free(nbuf);
    bi_parse_dec(&out->den, sl + 1);
    if (out->den.sign <= 0) die("Non-positive denominator in rational string");
    br_normalize(out);
}

/* mode: -1 rounds toward negative infinity (lower bound), +1 toward
   positive infinity (upper bound), 0 rounds half-to-even. */
static void br_to_dec12_mode(char *buf, size_t bufsz, const BigRat *q, int mode) {
    bool neg = q->num.sign < 0;
    BigInt absn, scale, scaled, quot, rem, twice, one, whole, frac;
    bi_init(&absn); bi_init(&scale); bi_init(&scaled); bi_init(&quot);
    bi_init(&rem); bi_init(&twice); bi_init(&one); bi_init(&whole); bi_init(&frac);
    bi_copy(&absn, &q->num);
    if (absn.sign < 0) absn.sign = 1;
    bi_set_u64(&scale, 1000000000000ULL);
    bi_set_u64(&one, 1);
    bi_mul(&scaled, &absn, &scale);
    bi_divmod_abs(&quot, &rem, &scaled, &q->den);
    bi_shl(&twice, &rem, 1);
    int c = bi_cmp(&twice, &q->den);
    bool round_up;
    if (mode == 0) {
        round_up = (c > 0 || (c == 0 && quot.len > 0 && (quot.d[0] & 1u) == 1u));
    } else {
        round_up = (!bi_is_zero(&rem) && ((mode > 0) != neg));
    }
    if (round_up) {
        bi_add(&quot, &quot, &one);
    }
    bi_divmod_abs(&whole, &frac, &quot, &scale);
    uint64_t frac_u = 0;
    if (frac.len >= 1) frac_u |= (uint64_t)frac.d[0];
    if (frac.len >= 2) frac_u |= ((uint64_t)frac.d[1] << 32);
    uint64_t whole_u = 0;
    if (whole.len >= 1) whole_u |= (uint64_t)whole.d[0];
    if (whole.len >= 2) whole_u |= ((uint64_t)whole.d[1] << 32);
    if (whole.len > 2) die("Whole part overflow in br_to_dec12_mode");
    const char *sgn = (neg && (whole_u != 0 || frac_u != 0)) ? "-" : "";
    snprintf(buf, bufsz, "%s%llu.%012llu", sgn, (unsigned long long)whole_u, (unsigned long long)frac_u);
    bi_free(&absn); bi_free(&scale); bi_free(&scaled); bi_free(&quot);
    bi_free(&rem); bi_free(&twice); bi_free(&one); bi_free(&whole); bi_free(&frac);
}

/* ========================================================================= */
/* Minimal Zero-Float JSON Parser                                            */
/* ========================================================================= */

typedef enum {
    J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ
} JsonType;

typedef struct JsonVal JsonVal;

typedef struct {
    char *key;
    JsonVal *val;
} JsonKV;

struct JsonVal {
    JsonType type;
    bool bval;
    char *sval;     /* used for J_STR and raw J_NUM token */
    JsonVal **arr;
    size_t len;
    JsonKV *kvs;
};

typedef struct {
    const char *src;
    size_t pos;
} JsonParser;

static void jp_skip(JsonParser *p) {
    while (p->src[p->pos] && isspace((unsigned char)p->src[p->pos])) p->pos++;
}

static char *jp_parse_string(JsonParser *p) {
    if (p->src[p->pos] != '"') die("JSON expected '\"'");
    p->pos++;
    size_t cap = 32, len = 0;
    char *buf = (char *)xmalloc(cap);
    while (p->src[p->pos] && p->src[p->pos] != '"') {
        char c = p->src[p->pos++];
        if (c == '\\') {
            char e = p->src[p->pos++];
            if (e == '"' || e == '\\' || e == '/') c = e;
            else if (e == 'n') c = '\n';
            else if (e == 't') c = '\t';
            else if (e == 'r') c = '\r';
            else die("Unsupported JSON escape");
        }
        if (len + 2 >= cap) {
            cap *= 2;
            buf = (char *)xrealloc(buf, cap);
        }
        buf[len++] = c;
    }
    if (p->src[p->pos] != '"') die("Unterminated JSON string");
    p->pos++;
    buf[len] = '\0';
    return buf;
}

static JsonVal *jp_parse_val(JsonParser *p);

static JsonVal *jp_parse_val(JsonParser *p) {
    jp_skip(p);
    char c = p->src[p->pos];
    JsonVal *v = (JsonVal *)xcalloc(1, sizeof(JsonVal));
    if (c == '"') {
        v->type = J_STR;
        v->sval = jp_parse_string(p);
        return v;
    }
    if (c == '{') {
        v->type = J_OBJ;
        p->pos++;
        jp_skip(p);
        size_t cap = 0;
        if (p->src[p->pos] == '}') {
            p->pos++;
            return v;
        }
        for (;;) {
            jp_skip(p);
            char *k = jp_parse_string(p);
            jp_skip(p);
            if (p->src[p->pos] != ':') die("JSON expected ':'");
            p->pos++;
            JsonVal *val = jp_parse_val(p);
            if (v->len == cap) {
                cap = cap ? cap * 2 : 8;
                v->kvs = (JsonKV *)xrealloc(v->kvs, cap * sizeof(JsonKV));
            }
            v->kvs[v->len].key = k;
            v->kvs[v->len].val = val;
            v->len++;
            jp_skip(p);
            if (p->src[p->pos] == ',') { p->pos++; continue; }
            if (p->src[p->pos] == '}') { p->pos++; break; }
            die("JSON expected ',' or '}'");
        }
        return v;
    }
    if (c == '[') {
        v->type = J_ARR;
        p->pos++;
        jp_skip(p);
        size_t cap = 0;
        if (p->src[p->pos] == ']') {
            p->pos++;
            return v;
        }
        for (;;) {
            JsonVal *el = jp_parse_val(p);
            if (v->len == cap) {
                cap = cap ? cap * 2 : 8;
                v->arr = (JsonVal **)xrealloc(v->arr, cap * sizeof(JsonVal *));
            }
            v->arr[v->len++] = el;
            jp_skip(p);
            if (p->src[p->pos] == ',') { p->pos++; continue; }
            if (p->src[p->pos] == ']') { p->pos++; break; }
            die("JSON expected ',' or ']'");
        }
        return v;
    }
    if (strncmp(p->src + p->pos, "true", 4) == 0) {
        v->type = J_BOOL; v->bval = true; p->pos += 4; return v;
    }
    if (strncmp(p->src + p->pos, "false", 5) == 0) {
        v->type = J_BOOL; v->bval = false; p->pos += 5; return v;
    }
    if (strncmp(p->src + p->pos, "null", 4) == 0) {
        v->type = J_NULL; p->pos += 4; return v;
    }
    if (c == '-' || isdigit((unsigned char)c)) {
        size_t st = p->pos;
        if (p->src[p->pos] == '-') p->pos++;
        while (isdigit((unsigned char)p->src[p->pos])) p->pos++;
        if (p->src[p->pos] == '.') {
            p->pos++;
            while (isdigit((unsigned char)p->src[p->pos])) p->pos++;
        }
        if (p->src[p->pos] == 'e' || p->src[p->pos] == 'E') {
            p->pos++;
            if (p->src[p->pos] == '+' || p->src[p->pos] == '-') p->pos++;
            while (isdigit((unsigned char)p->src[p->pos])) p->pos++;
        }
        size_t n = p->pos - st;
        v->type = J_NUM;
        v->sval = (char *)xmalloc(n + 1);
        memcpy(v->sval, p->src + st, n);
        v->sval[n] = '\0';
        return v;
    }
    die("Unexpected token in JSON");
    return NULL;
}

static void json_free(JsonVal *v) {
    if (!v) return;
    free(v->sval);
    if (v->type == J_ARR) {
        for (size_t i = 0; i < v->len; i++) json_free(v->arr[i]);
        free(v->arr);
    } else if (v->type == J_OBJ) {
        for (size_t i = 0; i < v->len; i++) {
            free(v->kvs[i].key);
            json_free(v->kvs[i].val);
        }
        free(v->kvs);
    }
    free(v);
}

static JsonVal *json_load_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) die("Could not open JSON file");
    if (fseek(fp, 0, SEEK_END) != 0) die("fseek failed");
    long sz = ftell(fp);
    if (sz < 0) die("ftell failed");
    rewind(fp);
    char *buf = (char *)xmalloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) die("fread failed");
    buf[sz] = '\0';
    fclose(fp);
    JsonParser jp = { buf, 0 };
    JsonVal *root = jp_parse_val(&jp);
    jp_skip(&jp);
    if (jp.src[jp.pos] != '\0') die("Trailing data in JSON");
    free(buf);
    return root;
}

static const JsonVal *j_get(const JsonVal *obj, const char *key) {
    if (!obj || obj->type != J_OBJ) die("JSON expected object");
    for (size_t i = 0; i < obj->len; i++) {
        if (strcmp(obj->kvs[i].key, key) == 0) return obj->kvs[i].val;
    }
    return NULL;
}

static const JsonVal *j_req(const JsonVal *obj, const char *key) {
    const JsonVal *v = j_get(obj, key);
    if (!v) {
        fprintf(stderr, "Missing JSON key: %s\n", key);
        exit(1);
    }
    return v;
}

static const char *j_str(const JsonVal *v) {
    if (!v || v->type != J_STR) die("JSON expected string");
    return v->sval;
}

static int64_t j_i64(const JsonVal *v) {
    if (!v || v->type != J_NUM) die("JSON expected integer");
    char *end = NULL;
    long long val = strtoll(v->sval, &end, 10);
    if (!end || *end != '\0') die("JSON expected exact integer");
    return (int64_t)val;
}

static bool j_bool(const JsonVal *v) {
    if (!v || v->type != J_BOOL) die("JSON expected boolean");
    return v->bval;
}

/* ========================================================================= */
/* Dense Rational Matrix Helpers & Exact Bareiss / LDL^T                     */
/* ========================================================================= */

typedef struct {
    size_t n;
    BigRat *a; /* n * n row-major */
} RatMat;

static RatMat rm_alloc(size_t n) {
    RatMat m;
    m.n = n;
    m.a = (BigRat *)xmalloc((n > 0 ? n * n : 1) * sizeof(BigRat));
    for (size_t i = 0; i < n * n; i++) br_init(&m.a[i]);
    return m;
}

static void rm_free(RatMat *m) {
    if (m->a) {
        for (size_t i = 0; i < m->n * m->n; i++) br_free(&m->a[i]);
        free(m->a);
    }
    m->a = NULL;
    m->n = 0;
}

static BigRat *rm_at(RatMat *m, size_t i, size_t j) { return &m->a[i * m->n + j]; }
static const BigRat *rm_cat(const RatMat *m, size_t i, size_t j) { return &m->a[i * m->n + j]; }

static RatMat rm_congruence(const RatMat *C, const RatMat *H) {
    size_t n = H->n;
    RatMat T = rm_alloc(n);
    BigRat prod;
    br_init(&prod);
    for (size_t i = 0; i < n; i++) {
        for (size_t k = 0; k <= i; k++) {
            const BigRat *cik = rm_cat(C, i, k);
            if (br_is_zero(cik)) continue;
            for (size_t j = 0; j < n; j++) {
                const BigRat *hkj = rm_cat(H, k, j);
                if (br_is_zero(hkj)) continue;
                br_mul(&prod, cik, hkj);
                br_add(rm_at(&T, i, j), rm_cat(&T, i, j), &prod);
            }
        }
    }
    RatMat M = rm_alloc(n);
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i; j < n; j++) {
            BigRat s;
            br_init(&s);
            for (size_t k = 0; k <= j; k++) {
                const BigRat *tik = rm_cat(&T, i, k);
                const BigRat *cjk = rm_cat(C, j, k);
                if (br_is_zero(tik) || br_is_zero(cjk)) continue;
                br_mul(&prod, tik, cjk);
                br_add(&s, &s, &prod);
            }
            br_copy(rm_at(&M, i, j), &s);
            br_copy(rm_at(&M, j, i), &s);
            br_free(&s);
        }
    }
    br_free(&prod);
    rm_free(&T);
    return M;
}

static void rm_inner(BigRat *out, const RatMat *A, const RatMat *B) {
    size_t n = A->n;
    br_set_i64(out, 0, 1);
    BigRat prod;
    br_init(&prod);
    for (size_t i = 0; i < n * n; i++) {
        if (!br_is_zero(&A->a[i]) && !br_is_zero(&B->a[i])) {
            br_mul(&prod, &A->a[i], &B->a[i]);
            br_add(out, out, &prod);
        }
    }
    br_free(&prod);
}

static bool rm_exact_ldlt_pd(const RatMat *M) {
    size_t n = M->n;
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i + 1; j < n; j++) {
            if (!br_eq(rm_cat(M, i, j), rm_cat(M, j, i))) die("Asymmetric matrix in LDL^T");
        }
    }
    RatMat A = rm_alloc(n);
    for (size_t i = 0; i < n * n; i++) br_copy(&A.a[i], &M->a[i]);
    BigRat fac, prod;
    br_init(&fac); br_init(&prod);
    bool ok = true;
    for (size_t k = 0; k < n; k++) {
        const BigRat *piv = rm_cat(&A, k, k);
        if (br_sign(piv) <= 0) {
            ok = false;
            break;
        }
        for (size_t i = k + 1; i < n; i++) {
            const BigRat *aik = rm_cat(&A, i, k);
            if (br_is_zero(aik)) continue;
            br_div(&fac, aik, piv);
            for (size_t j = i; j < n; j++) {
                const BigRat *akj = rm_cat(&A, k, j);
                if (br_is_zero(akj)) continue;
                br_mul(&prod, &fac, akj);
                br_sub(rm_at(&A, i, j), rm_cat(&A, i, j), &prod);
                br_copy(rm_at(&A, j, i), rm_cat(&A, i, j));
            }
        }
    }
    br_free(&fac); br_free(&prod);
    rm_free(&A);
    return ok;
}

typedef struct {
    bool is_pd;
    size_t scale_bits;
    size_t max_entry_bits;
    size_t max_piv_bits;
} BareissRes;

static BareissRes bareiss_int_pd(BigInt *A, size_t n) {
    BareissRes res = { true, 0, 0, 0 };
    for (size_t i = 0; i < n * n; i++) {
        size_t b = bi_bitlen(&A[i]);
        if (b > res.max_entry_bits) res.max_entry_bits = b;
    }
    BigInt prev, t1, t2, num, q;
    bi_init(&prev); bi_init(&t1); bi_init(&t2); bi_init(&num); bi_init(&q);
    bi_set_u64(&prev, 1);
    for (size_t k = 0; k < n; k++) {
        BigInt piv;
        bi_init(&piv);
        bi_copy(&piv, &A[k * n + k]);
        size_t b = bi_bitlen(&piv);
        if (b > res.max_piv_bits) res.max_piv_bits = b;
        if (piv.sign <= 0) {
            res.is_pd = false;
            bi_free(&piv);
            break;
        }
        for (size_t i = k + 1; i < n; i++) {
            BigInt wik;
            bi_init(&wik);
            bi_copy(&wik, &A[i * n + k]);
            for (size_t j = k + 1; j < n; j++) {
                bi_mul(&t1, &A[i * n + j], &piv);
                bi_mul(&t2, &wik, &A[k * n + j]);
                bi_sub(&num, &t1, &t2);
                bi_div_exact(&q, &num, &prev);
                bi_copy(&A[i * n + j], &q);
            }
            bi_free(&wik);
        }
        bi_copy(&prev, &piv);
        bi_free(&piv);
    }
    bi_free(&prev); bi_free(&t1); bi_free(&t2); bi_free(&num); bi_free(&q);
    return res;
}

static BareissRes rm_global_bareiss_pd(const RatMat *M) {
    size_t n = M->n;
    BigInt L;
    bi_init(&L);
    bi_set_u64(&L, 1);
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i; j < n; j++) {
            if (!br_eq(rm_cat(M, i, j), rm_cat(M, j, i))) die("Asymmetric matrix in global Bareiss");
            bi_lcm(&L, &L, &rm_cat(M, i, j)->den);
        }
    }
    BigInt *A = (BigInt *)xmalloc((n > 0 ? n * n : 1) * sizeof(BigInt));
    BigInt q;
    bi_init(&q);
    for (size_t i = 0; i < n * n; i++) {
        bi_init(&A[i]);
        bi_div_exact(&q, &L, &M->a[i].den);
        bi_mul(&A[i], &M->a[i].num, &q);
    }
    bi_free(&q);
    BareissRes res = bareiss_int_pd(A, n);
    res.scale_bits = bi_bitlen(&L);
    for (size_t i = 0; i < n * n; i++) bi_free(&A[i]);
    free(A);
    bi_free(&L);
    return res;
}

static void min_sq_cover(BigInt *out, const BigInt *n_in) {
    BigInt one;
    bi_init(&one);
    bi_set_u64(&one, 1);
    if (bi_cmp(n_in, &one) <= 0) {
        bi_set_u64(out, 1);
        bi_free(&one);
        return;
    }
    BigInt r, r2;
    bi_init(&r); bi_init(&r2);
    bi_isqrt(&r, n_in);
    bi_mul(&r2, &r, &r);
    if (bi_cmp(&r2, n_in) == 0) {
        bi_copy(out, &r);
        bi_free(&one); bi_free(&r); bi_free(&r2);
        return;
    }
    BigInt s, rem, q, p_bi, p2;
    bi_init(&s); bi_init(&rem); bi_init(&q); bi_init(&p_bi); bi_init(&p2);
    bi_set_u64(&s, 1);
    bi_copy(&rem, n_in);
    for (uint32_t p = 2; p <= 251; p += (p == 2 ? 1u : 2u)) {
        bi_set_u64(&p2, (uint64_t)p * (uint64_t)p);
        if (bi_cmp(&p2, &rem) > 0) break;
        if (bi_divmod_u32(NULL, &rem, p) == 0) {
            uint32_t exp = 0;
            while (bi_divmod_u32(&q, &rem, p) == 0) {
                bi_copy(&rem, &q);
                exp++;
            }
            uint32_t half = (exp + 1) / 2;
            for (uint32_t k = 0; k < half; k++) bi_mul_u32(&s, p);
        }
    }
    if (bi_cmp(&rem, &one) > 0) {
        bi_isqrt(&r, &rem);
        bi_mul(&r2, &r, &r);
        if (bi_cmp(&r2, &rem) == 0) bi_mul(&s, &s, &r);
        else bi_mul(&s, &s, &rem);
    }
    bi_copy(out, &s);
    bi_free(&one); bi_free(&r); bi_free(&r2);
    bi_free(&s); bi_free(&rem); bi_free(&q); bi_free(&p_bi); bi_free(&p2);
}

static BareissRes rm_graded_bareiss_pd(const RatMat *M) {
    size_t n = M->n;
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i; j < n; j++) {
            if (!br_eq(rm_cat(M, i, j), rm_cat(M, j, i))) die("Asymmetric matrix in graded Bareiss");
        }
    }
    BigInt *d = (BigInt *)xmalloc((n ? n : 1) * sizeof(BigInt));
    for (size_t i = 0; i < n; i++) {
        bi_init(&d[i]);
        bi_set_u64(&d[i], 1);
    }
    BigInt di, g, need, di2, rem_ii, cov, one;
    bi_init(&di); bi_init(&g); bi_init(&need); bi_init(&di2);
    bi_init(&rem_ii); bi_init(&cov); bi_init(&one);
    bi_set_u64(&one, 1);

    for (size_t i = 0; i < n; i++) {
        bi_set_u64(&di, 1);
        for (size_t j = 0; j < i; j++) {
            const BigInt *den = &rm_cat(M, i, j)->den;
            bi_gcd(&g, den, &d[j]);
            bi_div_exact(&need, den, &g);
            bi_lcm(&di, &di, &need);
        }
        const BigInt *den_ii = &rm_cat(M, i, i)->den;
        bi_mul(&di2, &di, &di);
        bi_gcd(&g, den_ii, &di2);
        bi_div_exact(&rem_ii, den_ii, &g);
        if (bi_cmp(&rem_ii, &one) > 0) {
            min_sq_cover(&cov, &rem_ii);
            bi_mul(&di, &di, &cov);
        }
        bi_copy(&d[i], &di);
    }
    bi_free(&di); bi_free(&g); bi_free(&need); bi_free(&di2);
    bi_free(&rem_ii); bi_free(&cov); bi_free(&one);

    size_t max_dbits = 0;
    for (size_t i = 0; i < n; i++) {
        size_t b = bi_bitlen(&d[i]);
        if (b > max_dbits) max_dbits = b;
    }

    BigInt *A = (BigInt *)xmalloc((n > 0 ? n * n : 1) * sizeof(BigInt));
    BigInt prod, q;
    bi_init(&prod); bi_init(&q);
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            size_t idx = i * n + j;
            bi_init(&A[idx]);
            bi_mul(&prod, &d[i], &d[j]);
            bi_div_exact(&q, &prod, &rm_cat(M, i, j)->den);
            bi_mul(&A[idx], &rm_cat(M, i, j)->num, &q);
        }
    }
    bi_free(&prod); bi_free(&q);
    BareissRes res = bareiss_int_pd(A, n);
    res.scale_bits = max_dbits;
    for (size_t i = 0; i < n * n; i++) bi_free(&A[i]);
    free(A);
    for (size_t i = 0; i < n; i++) bi_free(&d[i]);
    free(d);
    return res;
}

/* ========================================================================= */
/* Part 1: 1D Moments, Hankel & Orthogonal-Polynomial Basis Matrices         */
/* ========================================================================= */

static BigRat *moments_1d_anharmonic(const BigRat *E, const BigRat *m2, const BigRat *mu, const BigRat *g, size_t K) {
    if (br_sign(g) <= 0) die("Coupling g must be positive");
    BigRat *m = (BigRat *)xmalloc((K + 1) * sizeof(BigRat));
    for (size_t i = 0; i <= K; i++) br_init(&m[i]);
    br_set_i64(&m[0], 1, 1);
    if (K == 0) return m;
    br_copy(&m[1], m2);
    BigRat c1, c2, c3, rhs, term, den;
    br_init(&c1); br_init(&c2); br_init(&c3); br_init(&rhs); br_init(&term); br_init(&den);
    for (size_t r = 1; r < K; r++) {
        int64_t t = 2 * (int64_t)r - 1;
        br_set_i64(&c1, 4 * t, 1);
        br_mul(&rhs, &c1, E);
        br_mul(&rhs, &rhs, &m[r - 1]);
        if (r >= 2) {
            br_set_i64(&c2, t * (t - 1) * (t - 2), 1);
            br_mul(&term, &c2, &m[r - 2]);
            br_add(&rhs, &rhs, &term);
        }
        br_set_i64(&c3, 8 * (int64_t)r, 1);
        br_mul(&term, &c3, mu);
        br_mul(&term, &term, &m[r]);
        br_sub(&rhs, &rhs, &term);
        br_set_i64(&den, 4 * (2 * (int64_t)r + 1), 1);
        br_mul(&den, &den, g);
        br_div(&m[r + 1], &rhs, &den);
    }
    br_free(&c1); br_free(&c2); br_free(&c3); br_free(&rhs); br_free(&term); br_free(&den);
    return m;
}

static RatMat build_hankel_1d(const BigRat *m, size_t K) {
    size_t n = K + 1;
    RatMat H = rm_alloc(n);
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            if (((i + j) & 1u) == 0) {
                br_copy(rm_at(&H, i, j), &m[(i + j) / 2]);
            }
        }
    }
    return H;
}

static void split_even_odd(const RatMat *M, RatMat *ev, RatMat *od) {
    size_t n = M->n;
    size_t ne = (n + 1) / 2;
    size_t no = n / 2;
    *ev = rm_alloc(ne);
    *od = rm_alloc(no);
    for (size_t i = 0; i < ne; i++)
        for (size_t j = 0; j < ne; j++)
            br_copy(rm_at(ev, i, j), rm_cat(M, 2 * i, 2 * j));
    for (size_t i = 0; i < no; i++)
        for (size_t j = 0; j < no; j++)
            br_copy(rm_at(od, i, j), rm_cat(M, 2 * i + 1, 2 * j + 1));
}

static RatMat hermite_basis_1d(size_t K, const BigRat *alpha, const char *norm) {
    size_t n = K + 1;
    RatMat C = rm_alloc(n);
    BigRat one, inv_a, k_q, prod;
    br_init(&one); br_init(&inv_a); br_init(&k_q); br_init(&prod);
    br_set_i64(&one, 1, 1);
    br_div(&inv_a, &one, alpha);
    br_set_i64(rm_at(&C, 0, 0), 1, 1);
    if (K >= 1) br_copy(rm_at(&C, 1, 1), &inv_a);
    for (size_t k = 1; k < K; k++) {
        for (size_t j = 1; j <= k + 1; j++) {
            br_mul(&prod, &inv_a, rm_cat(&C, k, j - 1));
            br_add(rm_at(&C, k + 1, j), rm_cat(&C, k + 1, j), &prod);
        }
        br_set_i64(&k_q, (int64_t)k, 1);
        for (size_t j = 0; j < k; j++) {
            br_mul(&prod, &k_q, rm_cat(&C, k - 1, j));
            br_sub(rm_at(&C, k + 1, j), rm_cat(&C, k + 1, j), &prod);
        }
    }
    if (strcmp(norm, "isqrt") == 0 || strcmp(norm, "dyadic") == 0) {
        bool is_dyad = (strcmp(norm, "dyadic") == 0);
        BigInt fact, rint, sh_bi;
        bi_init(&fact); bi_init(&rint); bi_init(&sh_bi);
        bi_set_u64(&fact, 1);
        BigRat sc;
        br_init(&sc);
        for (size_t k = 0; k < n; k++) {
            if (k > 0) bi_mul_u32(&fact, (uint32_t)k);
            bi_isqrt(&rint, &fact);
            if (is_dyad) {
                size_t shift = bi_bitlen(&rint) - 1;
                if (shift > 0) {
                    BigInt one_bi;
                    bi_init(&one_bi);
                    bi_set_u64(&one_bi, 1);
                    bi_shl(&sh_bi, &one_bi, shift);
                    bi_free(&one_bi);
                    bi_set_u64(&sc.num, 1);
                    bi_copy(&sc.den, &sh_bi);
                    br_normalize(&sc);
                    for (size_t j = 0; j <= k; j++) br_mul(rm_at(&C, k, j), rm_cat(&C, k, j), &sc);
                }
            } else {
                bi_set_u64(&sc.num, 1);
                bi_copy(&sc.den, &rint);
                br_normalize(&sc);
                for (size_t j = 0; j <= k; j++) br_mul(rm_at(&C, k, j), rm_cat(&C, k, j), &sc);
            }
        }
        br_free(&sc);
        bi_free(&fact); bi_free(&rint); bi_free(&sh_bi);
    } else if (strcmp(norm, "none") != 0) {
        die("Unknown Hermite normalization");
    }
    br_free(&one); br_free(&inv_a); br_free(&k_q); br_free(&prod);
    return C;
}

static RatMat chebyshev_basis_1d(size_t K, const BigRat *R) {
    size_t n = K + 1;
    RatMat C = rm_alloc(n);
    BigRat one, two, inv_R, c2, prod;
    br_init(&one); br_init(&two); br_init(&inv_R); br_init(&c2); br_init(&prod);
    br_set_i64(&one, 1, 1);
    br_set_i64(&two, 2, 1);
    br_div(&inv_R, &one, R);
    br_mul(&c2, &two, &inv_R);
    br_set_i64(rm_at(&C, 0, 0), 1, 1);
    if (K >= 1) br_copy(rm_at(&C, 1, 1), &inv_R);
    for (size_t k = 1; k < K; k++) {
        for (size_t j = 1; j <= k + 1; j++) {
            br_mul(&prod, &c2, rm_cat(&C, k, j - 1));
            br_add(rm_at(&C, k + 1, j), rm_cat(&C, k + 1, j), &prod);
        }
        for (size_t j = 0; j < k; j++) {
            br_sub(rm_at(&C, k + 1, j), rm_cat(&C, k + 1, j), rm_cat(&C, k - 1, j));
        }
    }
    br_free(&one); br_free(&two); br_free(&inv_R); br_free(&c2); br_free(&prod);
    return C;
}

static RatMat legendre_basis_1d(size_t K, const BigRat *R) {
    size_t n = K + 1;
    RatMat C = rm_alloc(n);
    BigRat one, inv_R, ca, cb, prod;
    br_init(&one); br_init(&inv_R); br_init(&ca); br_init(&cb); br_init(&prod);
    br_set_i64(&one, 1, 1);
    br_div(&inv_R, &one, R);
    br_set_i64(rm_at(&C, 0, 0), 1, 1);
    if (K >= 1) br_copy(rm_at(&C, 1, 1), &inv_R);
    for (size_t k = 1; k < K; k++) {
        br_set_i64(&ca, (int64_t)(2 * k + 1), (int64_t)(k + 1));
        br_mul(&ca, &ca, &inv_R);
        br_set_i64(&cb, (int64_t)k, (int64_t)(k + 1));
        for (size_t j = 1; j <= k + 1; j++) {
            br_mul(&prod, &ca, rm_cat(&C, k, j - 1));
            br_add(rm_at(&C, k + 1, j), rm_cat(&C, k + 1, j), &prod);
        }
        for (size_t j = 0; j < k; j++) {
            br_mul(&prod, &cb, rm_cat(&C, k - 1, j));
            br_sub(rm_at(&C, k + 1, j), rm_cat(&C, k + 1, j), &prod);
        }
    }
    br_free(&one); br_free(&inv_R); br_free(&ca); br_free(&cb); br_free(&prod);
    return C;
}

/* ========================================================================= */
/* Sparse Rational Vectors / Polynomials (sorted by uint32_t key)            */
/* ========================================================================= */

typedef struct {
    uint32_t key;
    BigRat val;
} SparseTerm;

typedef struct {
    size_t len;
    size_t cap;
    SparseTerm *t;
} SparsePoly;

static void sp_init(SparsePoly *p) {
    p->len = 0;
    p->cap = 0;
    p->t = NULL;
}

static void sp_free(SparsePoly *p) {
    for (size_t i = 0; i < p->len; i++) br_free(&p->t[i].val);
    free(p->t);
    p->t = NULL;
    p->len = 0;
    p->cap = 0;
}

static void sp_copy(SparsePoly *dst, const SparsePoly *src) {
    sp_free(dst);
    if (src->len == 0) return;
    dst->t = (SparseTerm *)xmalloc(src->len * sizeof(SparseTerm));
    dst->cap = src->len;
    dst->len = src->len;
    for (size_t i = 0; i < src->len; i++) {
        dst->t[i].key = src->t[i].key;
        br_init(&dst->t[i].val);
        br_copy(&dst->t[i].val, &src->t[i].val);
    }
}

static void sp_add_term(SparsePoly *p, uint32_t key, const BigRat *v) {
    if (br_is_zero(v)) return;
    /* binary search */
    size_t lo = 0, hi = p->len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (p->t[mid].key < key) lo = mid + 1;
        else hi = mid;
    }
    if (lo < p->len && p->t[lo].key == key) {
        br_add(&p->t[lo].val, &p->t[lo].val, v);
        if (br_is_zero(&p->t[lo].val)) {
            br_free(&p->t[lo].val);
            memmove(&p->t[lo], &p->t[lo + 1], (p->len - lo - 1) * sizeof(SparseTerm));
            p->len--;
        }
        return;
    }
    if (p->len == p->cap) {
        p->cap = p->cap ? p->cap * 2 : 8;
        p->t = (SparseTerm *)xrealloc(p->t, p->cap * sizeof(SparseTerm));
    }
    if (lo < p->len) {
        memmove(&p->t[lo + 1], &p->t[lo], (p->len - lo) * sizeof(SparseTerm));
    }
    p->t[lo].key = key;
    br_init(&p->t[lo].val);
    br_copy(&p->t[lo].val, v);
    p->len++;
}

static void sp_axpy(SparsePoly *dst, const SparsePoly *src, const BigRat *scale) {
    if (br_is_zero(scale)) return;
    BigRat prod;
    br_init(&prod);
    for (size_t i = 0; i < src->len; i++) {
        br_mul(&prod, &src->t[i].val, scale);
        sp_add_term(dst, src->t[i].key, &prod);
    }
    br_free(&prod);
}

static void sp_scale(SparsePoly *p, const BigRat *scale) {
    if (br_is_zero(scale)) { sp_free(p); return; }
    for (size_t i = 0; i < p->len; i++) {
        br_mul(&p->t[i].val, &p->t[i].val, scale);
    }
}

static uint64_t comb_u64(uint32_t n, uint32_t k) {
    if (k > n) return 0;
    if (k > n - k) k = n - k;
    uint64_t r = 1;
    for (uint32_t i = 1; i <= k; i++) {
        r = (r * (uint64_t)(n - k + i)) / (uint64_t)i;
    }
    return r;
}

/* ========================================================================= */
/* Sparse Reversed RREF Engine (shared by 1D and 2D KMS-SDP builders)        */
/* ========================================================================= */

typedef struct {
    SparsePoly row;
    BigRat rhs;
} SparseEq;

typedef struct {
    bool has;
    SparsePoly row;
    BigRat rhs;
} RrefPivot;

typedef struct {
    size_t r_free;
    size_t *free_orig;
    BigRat *mc;
    SparsePoly *mv; /* key = free index 0..r_free-1 */
} AffineMap;

static void affine_free(AffineMap *am, size_t nv) {
    free(am->free_orig);
    for (size_t i = 0; i < nv; i++) {
        br_free(&am->mc[i]);
        sp_free(&am->mv[i]);
    }
    free(am->mc);
    free(am->mv);
}

static AffineMap solve_sparse_rref_reversed(const SparseEq *eqs, size_t neqs, size_t nv) {
    RrefPivot *pivs = (RrefPivot *)xcalloc(nv, sizeof(RrefPivot));
    BigRat one, inv, fac, nfac, prod;
    br_init(&one); br_init(&inv); br_init(&fac); br_init(&nfac); br_init(&prod);
    br_set_i64(&one, 1, 1);

    for (size_t e = 0; e < neqs; e++) {
        SparsePoly rrow;
        sp_init(&rrow);
        for (size_t i = 0; i < eqs[e].row.len; i++) {
            uint32_t c = eqs[e].row.t[i].key;
            sp_add_term(&rrow, (uint32_t)(nv - 1 - c), &eqs[e].row.t[i].val);
        }
        BigRat rrhs;
        br_init(&rrhs);
        br_copy(&rrhs, &eqs[e].rhs);

        while (rrow.len > 0) {
            uint32_t lead = rrow.t[0].key;
            if (pivs[lead].has) {
                br_copy(&fac, &rrow.t[0].val);
                br_copy(&nfac, &fac);
                bi_neg(&nfac.num);
                sp_axpy(&rrow, &pivs[lead].row, &nfac);
                br_mul(&prod, &fac, &pivs[lead].rhs);
                br_sub(&rrhs, &rrhs, &prod);
            } else {
                br_div(&inv, &one, &rrow.t[0].val);
                sp_scale(&rrow, &inv);
                br_mul(&rrhs, &rrhs, &inv);
                pivs[lead].has = true;
                pivs[lead].row = rrow;
                pivs[lead].rhs = rrhs;
                rrow.t = NULL; rrow.len = 0; rrow.cap = 0;
                br_init(&rrhs);
                break;
            }
        }
        sp_free(&rrow);
        br_free(&rrhs);
    }

    /* Back-substitution from largest lead down to 0 */
    for (size_t l = nv; l > 0; l--) {
        size_t lead = l - 1;
        if (!pivs[lead].has) continue;
        SparsePoly nr;
        sp_init(&nr);
        BigRat nrhs;
        br_init(&nrhs);
        br_copy(&nrhs, &pivs[lead].rhs);
        for (size_t i = 0; i < pivs[lead].row.len; i++) {
            uint32_t c = pivs[lead].row.t[i].key;
            const BigRat *v = &pivs[lead].row.t[i].val;
            if (c == lead) {
                sp_add_term(&nr, c, v);
            } else if (pivs[c].has) {
                br_mul(&prod, v, &pivs[c].rhs);
                br_sub(&nrhs, &nrhs, &prod);
                for (size_t j = 0; j < pivs[c].row.len; j++) {
                    uint32_t qc = pivs[c].row.t[j].key;
                    if (qc != c) {
                        br_mul(&prod, v, &pivs[c].row.t[j].val);
                        bi_neg(&prod.num);
                        sp_add_term(&nr, qc, &prod);
                    }
                }
            } else {
                sp_add_term(&nr, c, v);
            }
        }
        sp_free(&pivs[lead].row);
        br_free(&pivs[lead].rhs);
        pivs[lead].row = nr;
        pivs[lead].rhs = nrhs;
    }

    AffineMap am;
    am.r_free = 0;
    am.free_orig = (size_t *)xmalloc((nv ? nv : 1) * sizeof(size_t));
    size_t *fpos = (size_t *)xmalloc((nv ? nv : 1) * sizeof(size_t));
    for (size_t o = 0; o < nv; o++) {
        size_t rc = nv - 1 - o;
        if (!pivs[rc].has) {
            fpos[o] = am.r_free;
            am.free_orig[am.r_free++] = o;
        }
    }
    am.mc = (BigRat *)xmalloc((nv ? nv : 1) * sizeof(BigRat));
    am.mv = (SparsePoly *)xmalloc((nv ? nv : 1) * sizeof(SparsePoly));
    for (size_t o = 0; o < nv; o++) {
        br_init(&am.mc[o]);
        sp_init(&am.mv[o]);
        size_t rc = nv - 1 - o;
        if (pivs[rc].has) {
            br_copy(&am.mc[o], &pivs[rc].rhs);
            for (size_t i = 0; i < pivs[rc].row.len; i++) {
                uint32_t pc = pivs[rc].row.t[i].key;
                if (pc != rc) {
                    BigRat nv_neg;
                    br_init(&nv_neg);
                    br_copy(&nv_neg, &pivs[rc].row.t[i].val);
                    bi_neg(&nv_neg.num);
                    sp_add_term(&am.mv[o], (uint32_t)fpos[nv - 1 - pc], &nv_neg);
                    br_free(&nv_neg);
                }
            }
        } else {
            sp_add_term(&am.mv[o], (uint32_t)fpos[o], &one);
        }
    }

    for (size_t i = 0; i < nv; i++) {
        if (pivs[i].has) {
            sp_free(&pivs[i].row);
            br_free(&pivs[i].rhs);
        }
    }
    free(pivs);
    free(fpos);
    br_free(&one); br_free(&inv); br_free(&fac); br_free(&nfac); br_free(&prod);
    return am;
}

/* ========================================================================= */
/* KMS SDP Structure (shared by 1D and 2D exact verifiers)                   */
/* ========================================================================= */

typedef struct {
    char *name;
    size_t nb;
    RatMat M0;
    RatMat *Mk; /* array of length r */
} KmsBlock;

typedef struct {
    size_t r;
    uint32_t *free_moms; /* packed key */
    BigRat H0;
    BigRat *Hc;          /* length r */
    size_t nblocks;
    KmsBlock *blocks;
} KmsProblem;

static void kms_free(KmsProblem *p) {
    free(p->free_moms);
    br_free(&p->H0);
    for (size_t k = 0; k < p->r; k++) br_free(&p->Hc[k]);
    free(p->Hc);
    for (size_t b = 0; b < p->nblocks; b++) {
        free(p->blocks[b].name);
        rm_free(&p->blocks[b].M0);
        for (size_t k = 0; k < p->r; k++) rm_free(&p->blocks[b].Mk[k]);
        free(p->blocks[b].Mk);
    }
    free(p->blocks);
}

/* ========================================================================= */
/* Part 2: Exact 1D Weyl Algebra KMS-SDP & 1D Dyadic Hermite RR              */
/* ========================================================================= */

static uint32_t key1d(uint32_t a, uint32_t c) { return (a << 8) | c; }
static uint32_t k1_a(uint32_t k) { return k >> 8; }
static uint32_t k1_c(uint32_t k) { return k & 0xFFu; }

static SparsePoly p1_mul(const SparsePoly *p1, const SparsePoly *p2) {
    SparsePoly out;
    sp_init(&out);
    BigRat v12, coeff, term;
    br_init(&v12); br_init(&coeff); br_init(&term);
    for (size_t i = 0; i < p1->len; i++) {
        uint32_t a1 = k1_a(p1->t[i].key), c1 = k1_c(p1->t[i].key);
        for (size_t j = 0; j < p2->len; j++) {
            uint32_t a2 = k1_a(p2->t[j].key), c2 = k1_c(p2->t[j].key);
            br_mul(&v12, &p1->t[i].val, &p2->t[j].val);
            uint32_t lim = (c1 < a2) ? c1 : a2;
            uint64_t fall = 1;
            for (uint32_t r = 0; r <= lim; r++) {
                if (r > 0) fall *= (uint64_t)(a2 - r + 1);
                uint64_t mult = comb_u64(c1, r) * fall;
                br_set_i64(&coeff, (int64_t)mult, 1);
                br_mul(&term, &v12, &coeff);
                sp_add_term(&out, key1d(a1 + a2 - r, c1 + c2 - r), &term);
            }
        }
    }
    br_free(&v12); br_free(&coeff); br_free(&term);
    return out;
}

static SparsePoly p1_comm(const SparsePoly *H, const SparsePoly *op) {
    SparsePoly a = p1_mul(H, op);
    SparsePoly b = p1_mul(op, H);
    BigRat neg1;
    br_init(&neg1);
    br_set_i64(&neg1, -1, 1);
    sp_axpy(&a, &b, &neg1);
    sp_free(&b);
    br_free(&neg1);
    return a;
}

static SparsePoly p1_dag(const SparsePoly *p) {
    SparsePoly out;
    sp_init(&out);
    BigRat coeff, term;
    br_init(&coeff); br_init(&term);
    for (size_t i = 0; i < p->len; i++) {
        uint32_t a = k1_a(p->t[i].key), c = k1_c(p->t[i].key);
        int64_t sgn = (c & 1u) ? -1 : 1;
        uint32_t lim = (c < a) ? c : a;
        uint64_t fall = 1;
        for (uint32_t r = 0; r <= lim; r++) {
            if (r > 0) fall *= (uint64_t)(a - r + 1);
            int64_t mult = sgn * (int64_t)(comb_u64(c, r) * fall);
            br_set_i64(&coeff, mult, 1);
            br_mul(&term, &p->t[i].val, &coeff);
            sp_add_term(&out, key1d(a - r, c - r), &term);
        }
    }
    br_free(&coeff); br_free(&term);
    return out;
}

static int cmp_moms_1d(const void *pa, const void *pb) {
    uint32_t x = *(const uint32_t *)pa;
    uint32_t y = *(const uint32_t *)pb;
    uint32_t ax = k1_a(x), cx = k1_c(x);
    uint32_t ay = k1_a(y), cy = k1_c(y);
    uint32_t wx = ax + 2 * cx, wy = ay + 2 * cy;
    if (wx != wy) return (wx < wy) ? -1 : 1;
    if (cx != cy) return (cx < cy) ? -1 : 1;
    return (x < y) ? -1 : (x > y ? 1 : 0);
}

static size_t filter_comm_1d(const SparsePoly *H, SparsePoly *ops, size_t nops) {
    typedef struct { uint32_t lead; SparsePoly row; } Piv;
    Piv *pivs = NULL;
    size_t npivs = 0, cap = 0;
    size_t kept = 0;
    BigRat one, inv, fac;
    br_init(&one); br_init(&inv); br_init(&fac);
    br_set_i64(&one, 1, 1);

    for (size_t i = 0; i < nops; i++) {
        SparsePoly vec = p1_comm(H, &ops[i]);
        bool indep = false;
        while (vec.len > 0) {
            uint32_t lead = vec.t[0].key;
            size_t found = npivs;
            for (size_t p = 0; p < npivs; p++) {
                if (pivs[p].lead == lead) { found = p; break; }
            }
            if (found < npivs) {
                br_copy(&fac, &vec.t[0].val);
                bi_neg(&fac.num);
                sp_axpy(&vec, &pivs[found].row, &fac);
            } else {
                br_div(&inv, &one, &vec.t[0].val);
                sp_scale(&vec, &inv);
                if (npivs == cap) {
                    cap = cap ? cap * 2 : 16;
                    pivs = (Piv *)xrealloc(pivs, cap * sizeof(Piv));
                }
                pivs[npivs].lead = lead;
                pivs[npivs].row = vec;
                vec.t = NULL; vec.len = 0; vec.cap = 0;
                npivs++;
                indep = true;
                break;
            }
        }
        sp_free(&vec);
        if (indep) {
            if (kept != i) {
                ops[kept] = ops[i];
                ops[i].t = NULL; ops[i].len = 0; ops[i].cap = 0;
            }
            kept++;
        } else {
            sp_free(&ops[i]);
        }
    }
    for (size_t p = 0; p < npivs; p++) sp_free(&pivs[p].row);
    free(pivs);
    br_free(&one); br_free(&inv); br_free(&fac);
    return kept;
}

static KmsProblem build_1d_kms_exact(const BigRat *mu, const BigRat *g, size_t LM, size_t LK) {
    SparsePoly H;
    sp_init(&H);
    BigRat neg1, one;
    br_init(&neg1); br_init(&one);
    br_set_i64(&neg1, -1, 1);
    br_set_i64(&one, 1, 1);
    sp_add_term(&H, key1d(0, 2), &neg1);
    sp_add_term(&H, key1d(2, 0), mu);
    sp_add_term(&H, key1d(4, 0), g);

    /* Build M and K even/odd blocks */
    typedef struct { const char *name; bool is_K; SparsePoly *ops; size_t nops; } RawOps;
    RawOps rblks[4];
    size_t max_ws[2] = { LM, LK };
    for (int kind = 0; kind < 2; kind++) {
        size_t mw = max_ws[kind];
        size_t max_n = (mw + 1) * (mw + 1);
        SparsePoly *ev = (SparsePoly *)xcalloc(max_n, sizeof(SparsePoly));
        SparsePoly *od = (SparsePoly *)xcalloc(max_n, sizeof(SparsePoly));
        size_t nev = 0, nod = 0;
        for (size_t a = 0; a <= mw; a++) {
            for (size_t c = 0; c <= (mw - a) / 2; c++) {
                SparsePoly op;
                sp_init(&op);
                sp_add_term(&op, key1d((uint32_t)a, (uint32_t)c), &one);
                if (((a + c) & 1u) == 0) ev[nev++] = op;
                else od[nod++] = op;
            }
        }
        if (kind == 1) {
            nev = filter_comm_1d(&H, ev, nev);
            nod = filter_comm_1d(&H, od, nod);
        }
        rblks[2 * kind].name = (kind == 0) ? "M_even" : "K_even";
        rblks[2 * kind].is_K = (kind == 1);
        rblks[2 * kind].ops = ev;
        rblks[2 * kind].nops = nev;
        rblks[2 * kind + 1].name = (kind == 0) ? "M_odd" : "K_odd";
        rblks[2 * kind + 1].is_K = (kind == 1);
        rblks[2 * kind + 1].ops = od;
        rblks[2 * kind + 1].nops = nod;
    }

    size_t max_w = 2 * LM;
    if (2 * LK + 2 > max_w) max_w = 2 * LK + 2;
    if (4 > max_w) max_w = 4;

    uint32_t *moms = (uint32_t *)xmalloc((max_w + 1) * (max_w + 1) * sizeof(uint32_t));
    size_t nv = 0;
    for (size_t a = 0; a <= max_w; a++) {
        for (size_t c = 0; c <= (max_w - a) / 2; c++) {
            if (((a + c) & 1u) == 0) moms[nv++] = key1d((uint32_t)a, (uint32_t)c);
        }
    }
    qsort(moms, nv, sizeof(uint32_t), cmp_moms_1d);

    /* Lookup table from key1d to index */
    int *midx = (int *)xmalloc(65536 * sizeof(int));
    for (size_t i = 0; i < 65536; i++) midx[i] = -1;
    for (size_t i = 0; i < nv; i++) midx[moms[i]] = (int)i;

    size_t eq_cap = nv + (max_w + 1) * (max_w + 1) + 4;
    SparseEq *eqs = (SparseEq *)xcalloc(eq_cap, sizeof(SparseEq));
    size_t neqs = 0;

    /* Normalization: <1> = 1 */
    sp_init(&eqs[neqs].row);
    sp_add_term(&eqs[neqs].row, (uint32_t)midx[key1d(0, 0)], &one);
    br_init(&eqs[neqs].rhs);
    br_set_i64(&eqs[neqs].rhs, 1, 1);
    neqs++;

    /* Reality: <m^dag> - <m> = 0 */
    for (size_t i = 0; i < nv; i++) {
        SparsePoly mp;
        sp_init(&mp);
        sp_add_term(&mp, moms[i], &one);
        SparsePoly dg = p1_dag(&mp);
        sp_free(&mp);
        SparsePoly row;
        sp_init(&row);
        for (size_t t = 0; t < dg.len; t++) {
            int idx = midx[dg.t[t].key];
            if (idx >= 0) sp_add_term(&row, (uint32_t)idx, &dg.t[t].val);
        }
        sp_free(&dg);
        sp_add_term(&row, (uint32_t)i, &neg1);
        if (row.len > 0) {
            eqs[neqs].row = row;
            br_init(&eqs[neqs].rhs);
            neqs++;
        } else {
            sp_free(&row);
        }
    }

    /* Heisenberg <[H, O]> = 0 */
    for (size_t a = 0; a < max_w; a++) {
        for (size_t c = 0; c <= (max_w - 1 - a) / 2; c++) {
            SparsePoly O;
            sp_init(&O);
            sp_add_term(&O, key1d((uint32_t)a, (uint32_t)c), &one);
            SparsePoly cm = p1_comm(&H, &O);
            sp_free(&O);
            bool all_in = true;
            SparsePoly row;
            sp_init(&row);
            for (size_t t = 0; t < cm.len; t++) {
                uint32_t ka = k1_a(cm.t[t].key), kc = k1_c(cm.t[t].key);
                if (((ka + kc) & 1u) != 0) continue;
                int idx = midx[cm.t[t].key];
                if (idx < 0) { all_in = false; break; }
                sp_add_term(&row, (uint32_t)idx, &cm.t[t].val);
            }
            sp_free(&cm);
            if (all_in && row.len > 0) {
                eqs[neqs].row = row;
                br_init(&eqs[neqs].rhs);
                neqs++;
            } else {
                sp_free(&row);
            }
        }
    }

    AffineMap am = solve_sparse_rref_reversed(eqs, neqs, nv);
    for (size_t e = 0; e < neqs; e++) { sp_free(&eqs[e].row); br_free(&eqs[e].rhs); }
    free(eqs);

    size_t r_all = am.r_free;
    BigRat H0;
    br_init(&H0);
    BigRat *Hc_all = (BigRat *)xmalloc((r_all ? r_all : 1) * sizeof(BigRat));
    for (size_t k = 0; k < r_all; k++) br_init(&Hc_all[k]);

    /* Helper lambda-like expansion of SparsePoly to affine (c0, cv[0..r_all-1]) */
    BigRat prod;
    br_init(&prod);
    for (size_t t = 0; t < H.len; t++) {
        uint32_t ka = k1_a(H.t[t].key), kc = k1_c(H.t[t].key);
        if (((ka + kc) & 1u) != 0) continue;
        int idx = midx[H.t[t].key];
        br_mul(&prod, &H.t[t].val, &am.mc[idx]);
        br_add(&H0, &H0, &prod);
        for (size_t j = 0; j < am.mv[idx].len; j++) {
            br_mul(&prod, &H.t[t].val, &am.mv[idx].t[j].val);
            size_t fk = am.mv[idx].t[j].key;
            br_add(&Hc_all[fk], &Hc_all[fk], &prod);
        }
    }

    KmsBlock *raw_blks = (KmsBlock *)xcalloc(4, sizeof(KmsBlock));
    for (size_t bi = 0; bi < 4; bi++) {
        size_t nb = rblks[bi].nops;
        raw_blks[bi].name = xstrdup(rblks[bi].name);
        raw_blks[bi].nb = nb;
        raw_blks[bi].M0 = rm_alloc(nb);
        raw_blks[bi].Mk = (RatMat *)xmalloc((r_all ? r_all : 1) * sizeof(RatMat));
        for (size_t k = 0; k < r_all; k++) raw_blks[bi].Mk[k] = rm_alloc(nb);

        SparsePoly *dags = (SparsePoly *)xmalloc((nb ? nb : 1) * sizeof(SparsePoly));
        SparsePoly *rhs_ops = (SparsePoly *)xmalloc((nb ? nb : 1) * sizeof(SparsePoly));
        for (size_t i = 0; i < nb; i++) {
            dags[i] = p1_dag(&rblks[bi].ops[i]);
            if (rblks[bi].is_K) rhs_ops[i] = p1_comm(&H, &rblks[bi].ops[i]);
            else { sp_init(&rhs_ops[i]); sp_copy(&rhs_ops[i], &rblks[bi].ops[i]); }
        }
        for (size_t i = 0; i < nb; i++) {
            for (size_t j = i; j < nb; j++) {
                SparsePoly pr = p1_mul(&dags[i], &rhs_ops[j]);
                BigRat c0;
                br_init(&c0);
                for (size_t t = 0; t < pr.len; t++) {
                    uint32_t ka = k1_a(pr.t[t].key), kc = k1_c(pr.t[t].key);
                    if (((ka + kc) & 1u) != 0) continue;
                    int idx = midx[pr.t[t].key];
                    if (idx < 0) die("1D moment out of range");
                    br_mul(&prod, &pr.t[t].val, &am.mc[idx]);
                    br_add(&c0, &c0, &prod);
                    for (size_t m_i = 0; m_i < am.mv[idx].len; m_i++) {
                        br_mul(&prod, &pr.t[t].val, &am.mv[idx].t[m_i].val);
                        size_t fk = am.mv[idx].t[m_i].key;
                        br_add(rm_at(&raw_blks[bi].Mk[fk], i, j), rm_cat(&raw_blks[bi].Mk[fk], i, j), &prod);
                    }
                }
                br_copy(rm_at(&raw_blks[bi].M0, i, j), &c0);
                br_copy(rm_at(&raw_blks[bi].M0, j, i), &c0);
                for (size_t k = 0; k < r_all; k++) {
                    br_copy(rm_at(&raw_blks[bi].Mk[k], j, i), rm_cat(&raw_blks[bi].Mk[k], i, j));
                }
                br_free(&c0);
                sp_free(&pr);
            }
        }
        for (size_t i = 0; i < nb; i++) {
            sp_free(&dags[i]);
            sp_free(&rhs_ops[i]);
            sp_free(&rblks[bi].ops[i]);
        }
        free(dags);
        free(rhs_ops);
        free(rblks[bi].ops);
    }

    /* Filter active free variables u_idx */
    size_t *u_idx = (size_t *)xmalloc((r_all ? r_all : 1) * sizeof(size_t));
    size_t r_act = 0;
    for (size_t k = 0; k < r_all; k++) {
        bool used = !br_is_zero(&Hc_all[k]);
        for (size_t bi = 0; bi < 4 && !used; bi++) {
            size_t nb = raw_blks[bi].nb;
            for (size_t i = 0; i < nb * nb; i++) {
                if (!br_is_zero(&raw_blks[bi].Mk[k].a[i])) { used = true; break; }
            }
        }
        if (used) u_idx[r_act++] = k;
    }

    KmsProblem prob;
    prob.r = r_act;
    prob.free_moms = (uint32_t *)xmalloc((r_act ? r_act : 1) * sizeof(uint32_t));
    prob.H0 = H0;
    prob.Hc = (BigRat *)xmalloc((r_act ? r_act : 1) * sizeof(BigRat));
    for (size_t i = 0; i < r_act; i++) {
        prob.free_moms[i] = moms[am.free_orig[u_idx[i]]];
        br_init(&prob.Hc[i]);
        br_copy(&prob.Hc[i], &Hc_all[u_idx[i]]);
    }
    prob.nblocks = 4;
    prob.blocks = (KmsBlock *)xcalloc(4, sizeof(KmsBlock));
    for (size_t bi = 0; bi < 4; bi++) {
        prob.blocks[bi].name = raw_blks[bi].name;
        prob.blocks[bi].nb = raw_blks[bi].nb;
        prob.blocks[bi].M0 = raw_blks[bi].M0;
        prob.blocks[bi].Mk = (RatMat *)xmalloc((r_act ? r_act : 1) * sizeof(RatMat));
        for (size_t i = 0; i < r_act; i++) {
            size_t k = u_idx[i];
            prob.blocks[bi].Mk[i] = raw_blks[bi].Mk[k];
            raw_blks[bi].Mk[k].a = NULL;
            raw_blks[bi].Mk[k].n = 0;
        }
        for (size_t k = 0; k < r_all; k++) rm_free(&raw_blks[bi].Mk[k]);
        free(raw_blks[bi].Mk);
    }
    free(raw_blks);
    for (size_t k = 0; k < r_all; k++) br_free(&Hc_all[k]);
    free(Hc_all);
    free(u_idx);
    affine_free(&am, nv);
    free(moms);
    free(midx);
    sp_free(&H);
    br_free(&neg1); br_free(&one); br_free(&prod);
    return prob;
}

static void verify_1d_hermite_rr_cert_json(const JsonVal *cert, BigRat *E_hi_out) {
    BigRat mu, g, omega, expected;
    br_init(&mu); br_init(&g); br_init(&omega); br_init(&expected);
    br_parse_str(&mu, j_str(j_req(cert, "mu")));
    br_parse_str(&g, j_str(j_req(cert, "g")));
    int64_t parity = j_i64(j_req(cert, "parity"));
    br_parse_str(&omega, j_str(j_req(cert, "omega")));
    int64_t D = j_i64(j_req(cert, "D"));
    const JsonVal *tv = j_req(cert, "trial_vector");
    if (tv->type != J_ARR || (int64_t)tv->len != D + 1) die("1D RR trial_vector size mismatch");
    if ((parity != 0 && parity != 1) || D < 0 || br_sign(&omega) <= 0 || br_sign(&g) <= 0) {
        die("Invalid 1D Hermite RR parameters");
    }
    size_t N_basis = (size_t)(D + 1);
    size_t N_max = 2 * N_basis + 8;

    BigInt *fact = (BigInt *)xmalloc((N_max + 2) * sizeof(BigInt));
    for (size_t k = 0; k <= N_max + 1; k++) bi_init(&fact[k]);
    bi_set_u64(&fact[0], 1);
    for (size_t k = 1; k <= N_max + 1; k++) {
        bi_copy(&fact[k], &fact[k - 1]);
        bi_mul_u32(&fact[k], (uint32_t)k);
    }

    size_t *N_idx = (size_t *)xmalloc(N_basis * sizeof(size_t));
    BigRat *scales = (BigRat *)xmalloc(N_basis * sizeof(BigRat));
    BigRat *S = (BigRat *)xmalloc(N_basis * sizeof(BigRat));
    BigInt rint, one_bi, sh_bi;
    bi_init(&rint); bi_init(&one_bi); bi_init(&sh_bi);
    bi_set_u64(&one_bi, 1);

    for (size_t k = 0; k < N_basis; k++) {
        N_idx[k] = 2 * k + (size_t)parity;
        br_init(&scales[k]);
        bi_isqrt(&rint, &fact[N_idx[k]]);
        size_t shift = bi_bitlen(&rint) - 1;
        bi_shl(&sh_bi, &one_bi, shift);
        bi_set_u64(&scales[k].num, 1);
        bi_copy(&scales[k].den, &sh_bi);
        br_normalize(&scales[k]);

        br_init(&S[k]);
        BigRat f_q;
        br_init(&f_q);
        bi_copy(&f_q.num, &fact[N_idx[k]]);
        bi_set_u64(&f_q.den, 1);
        br_mul(&S[k], &f_q, &scales[k]);
        br_mul(&S[k], &S[k], &scales[k]);
        br_free(&f_q);
    }
    bi_free(&rint); bi_free(&one_bi); bi_free(&sh_bi);

    BigRat two, four, c_p2, c_x2, c_x4, tmp;
    br_init(&two); br_init(&four); br_init(&c_p2); br_init(&c_x2); br_init(&c_x4); br_init(&tmp);
    br_set_i64(&two, 2, 1);
    br_set_i64(&four, 4, 1);
    br_div(&c_p2, &omega, &two);
    br_mul(&tmp, &two, &omega);
    br_div(&c_x2, &mu, &tmp);
    br_mul(&tmp, &four, &omega);
    br_mul(&tmp, &tmp, &omega);
    br_div(&c_x4, &g, &tmp);

    RatMat H = rm_alloc(N_basis);
    BigRat *vec_x2 = (BigRat *)xmalloc((N_max + 2) * sizeof(BigRat));
    BigRat *vec_x4 = (BigRat *)xmalloc((N_max + 2) * sizeof(BigRat));
    BigRat *vec_p2 = (BigRat *)xmalloc((N_max + 2) * sizeof(BigRat));
    for (size_t m = 0; m <= N_max + 1; m++) {
        br_init(&vec_x2[m]); br_init(&vec_x4[m]); br_init(&vec_p2[m]);
    }
    BigRat c_mid, c_dn, prod, f_q;
    br_init(&c_mid); br_init(&c_dn); br_init(&prod); br_init(&f_q);

    for (size_t j = 0; j < N_basis; j++) {
        size_t nj = N_idx[j];
        for (size_t m = 0; m <= N_max; m++) {
            br_set_i64(&vec_x2[m], 0, 1);
            br_set_i64(&vec_x4[m], 0, 1);
            br_set_i64(&vec_p2[m], 0, 1);
        }
        /* apply x2_2w and p2_2invw to scales[j] |nj> */
        br_copy(&vec_x2[nj + 2], &scales[j]);
        br_set_i64(&c_mid, (int64_t)(2 * nj + 1), 1);
        br_mul(&vec_x2[nj], &scales[j], &c_mid);
        if (nj >= 2) {
            br_set_i64(&c_dn, (int64_t)(nj * (nj - 1)), 1);
            br_mul(&vec_x2[nj - 2], &scales[j], &c_dn);
        }

        br_copy(&vec_p2[nj + 2], &scales[j]); bi_neg(&vec_p2[nj + 2].num);
        br_mul(&vec_p2[nj], &scales[j], &c_mid);
        if (nj >= 2) {
            br_mul(&vec_p2[nj - 2], &scales[j], &c_dn); bi_neg(&vec_p2[nj - 2].num);
        }

        /* apply x2_2w to vec_x2 -> vec_x4 */
        for (size_t m = 0; m <= nj + 2; m++) {
            if (br_is_zero(&vec_x2[m])) continue;
            br_add(&vec_x4[m + 2], &vec_x4[m + 2], &vec_x2[m]);
            br_set_i64(&c_mid, (int64_t)(2 * m + 1), 1);
            br_mul(&prod, &vec_x2[m], &c_mid);
            br_add(&vec_x4[m], &vec_x4[m], &prod);
            if (m >= 2) {
                br_set_i64(&c_dn, (int64_t)(m * (m - 1)), 1);
                br_mul(&prod, &vec_x2[m], &c_dn);
                br_add(&vec_x4[m - 2], &vec_x4[m - 2], &prod);
            }
        }

        for (size_t i = 0; i < N_basis; i++) {
            size_t ni = N_idx[i];
            BigRat hv;
            br_init(&hv);
            br_mul(&prod, &c_p2, &vec_p2[ni]); br_add(&hv, &hv, &prod);
            br_mul(&prod, &c_x2, &vec_x2[ni]); br_add(&hv, &hv, &prod);
            br_mul(&prod, &c_x4, &vec_x4[ni]); br_add(&hv, &hv, &prod);
            bi_copy(&f_q.num, &fact[ni]); bi_set_u64(&f_q.den, 1);
            br_mul(&prod, &scales[i], &f_q);
            br_mul(rm_at(&H, i, j), &prod, &hv);
            br_free(&hv);
        }
    }

    BigRat *vq = (BigRat *)xmalloc(N_basis * sizeof(BigRat));
    for (size_t i = 0; i < N_basis; i++) {
        br_init(&vq[i]);
        br_parse_str(&vq[i], j_str(tv->arr[i]));
    }
    BigRat num, den;
    br_init(&num); br_init(&den);
    for (size_t i = 0; i < N_basis; i++) {
        br_mul(&prod, &vq[i], &S[i]);
        br_mul(&prod, &prod, &vq[i]);
        br_add(&den, &den, &prod);
        for (size_t j = 0; j < N_basis; j++) {
            if (!br_is_zero(rm_cat(&H, i, j))) {
                br_mul(&prod, &vq[i], rm_cat(&H, i, j));
                br_mul(&prod, &prod, &vq[j]);
                br_add(&num, &num, &prod);
            }
        }
    }
    if (br_sign(&den) <= 0) die("1D RR trial vector norm must be positive");
    br_div(E_hi_out, &num, &den);
    br_parse_str(&expected, j_str(j_req(cert, "E_hi")));
    if (!br_eq(E_hi_out, &expected)) die("1D Hermite RR E_hi mismatch");

    for (size_t i = 0; i < N_basis; i++) { br_free(&vq[i]); br_free(&scales[i]); br_free(&S[i]); }
    free(vq); free(scales); free(S); free(N_idx);
    for (size_t m = 0; m <= N_max + 1; m++) {
        br_free(&vec_x2[m]); br_free(&vec_x4[m]); br_free(&vec_p2[m]);
        bi_free(&fact[m]);
    }
    free(vec_x2); free(vec_x4); free(vec_p2); free(fact);
    rm_free(&H);
    br_free(&mu); br_free(&g); br_free(&omega); br_free(&expected);
    br_free(&two); br_free(&four); br_free(&c_p2); br_free(&c_x2); br_free(&c_x4); br_free(&tmp);
    br_free(&c_mid); br_free(&c_dn); br_free(&prod); br_free(&f_q);
    br_free(&num); br_free(&den);
}

/* ========================================================================= */
/* Part 3: Exact 2D Yang-Mills Real Weyl Algebra, D4 & Facial Reduction      */
/* ========================================================================= */

static uint32_t key2d(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    return (a << 24) | (b << 16) | (c << 8) | d;
}
static uint32_t k2_a(uint32_t k) { return (k >> 24) & 0xFFu; }
static uint32_t k2_b(uint32_t k) { return (k >> 16) & 0xFFu; }
static uint32_t k2_c(uint32_t k) { return (k >> 8) & 0xFFu; }
static uint32_t k2_d(uint32_t k) { return k & 0xFFu; }
static uint32_t wdeg_2d(uint32_t k) {
    return k2_a(k) + k2_b(k) + 2 * (k2_c(k) + k2_d(k));
}

static bool canon_d4(uint32_t k, uint32_t *out) {
    uint32_t a = k2_a(k), b = k2_b(k), c = k2_c(k), d = k2_d(k);
    if (((a + c) & 1u) != 0 || ((b + d) & 1u) != 0) return false;
    uint32_t sw = key2d(b, a, d, c);
    *out = (k <= sw) ? k : sw;
    return true;
}

static SparsePoly p2_mul(const SparsePoly *p1, const SparsePoly *p2) {
    SparsePoly out;
    sp_init(&out);
    BigRat v12, coeff, term;
    br_init(&v12); br_init(&coeff); br_init(&term);
    for (size_t i = 0; i < p1->len; i++) {
        uint32_t a1 = k2_a(p1->t[i].key), b1 = k2_b(p1->t[i].key);
        uint32_t c1 = k2_c(p1->t[i].key), d1 = k2_d(p1->t[i].key);
        for (size_t j = 0; j < p2->len; j++) {
            uint32_t a2 = k2_a(p2->t[j].key), b2 = k2_b(p2->t[j].key);
            uint32_t c2 = k2_c(p2->t[j].key), d2 = k2_d(p2->t[j].key);
            br_mul(&v12, &p1->t[i].val, &p2->t[j].val);
            uint32_t lx = (c1 < a2) ? c1 : a2;
            uint32_t ly = (d1 < b2) ? d1 : b2;
            uint64_t fx = 1;
            for (uint32_t rx = 0; rx <= lx; rx++) {
                if (rx > 0) fx *= (uint64_t)(a2 - rx + 1);
                uint64_t kx = comb_u64(c1, rx) * fx;
                uint64_t fy = 1;
                for (uint32_t ry = 0; ry <= ly; ry++) {
                    if (ry > 0) fy *= (uint64_t)(b2 - ry + 1);
                    uint64_t ky = comb_u64(d1, ry) * fy;
                    br_set_i64(&coeff, (int64_t)(kx * ky), 1);
                    br_mul(&term, &v12, &coeff);
                    sp_add_term(&out, key2d(a1 + a2 - rx, b1 + b2 - ry, c1 + c2 - rx, d1 + d2 - ry), &term);
                }
            }
        }
    }
    br_free(&v12); br_free(&coeff); br_free(&term);
    return out;
}

static SparsePoly p2_comm(const SparsePoly *H, const SparsePoly *op) {
    SparsePoly a = p2_mul(H, op);
    SparsePoly b = p2_mul(op, H);
    BigRat neg1;
    br_init(&neg1);
    br_set_i64(&neg1, -1, 1);
    sp_axpy(&a, &b, &neg1);
    sp_free(&b);
    br_free(&neg1);
    return a;
}

static SparsePoly p2_dag(const SparsePoly *p) {
    SparsePoly out;
    sp_init(&out);
    BigRat coeff, term;
    br_init(&coeff); br_init(&term);
    for (size_t i = 0; i < p->len; i++) {
        uint32_t a = k2_a(p->t[i].key), b = k2_b(p->t[i].key);
        uint32_t c = k2_c(p->t[i].key), d = k2_d(p->t[i].key);
        int64_t sgn = ((c + d) & 1u) ? -1 : 1;
        uint32_t lx = (c < a) ? c : a;
        uint32_t ly = (d < b) ? d : b;
        uint64_t fx = 1;
        for (uint32_t rx = 0; rx <= lx; rx++) {
            if (rx > 0) fx *= (uint64_t)(a - rx + 1);
            uint64_t kx = comb_u64(c, rx) * fx;
            uint64_t fy = 1;
            for (uint32_t ry = 0; ry <= ly; ry++) {
                if (ry > 0) fy *= (uint64_t)(b - ry + 1);
                uint64_t ky = comb_u64(d, ry) * fy;
                br_set_i64(&coeff, sgn * (int64_t)(kx * ky), 1);
                br_mul(&term, &p->t[i].val, &coeff);
                sp_add_term(&out, key2d(a - rx, b - ry, c - rx, d - ry), &term);
            }
        }
    }
    br_free(&coeff); br_free(&term);
    return out;
}

static SparsePoly reduce_d4(const SparsePoly *p) {
    SparsePoly out;
    sp_init(&out);
    for (size_t i = 0; i < p->len; i++) {
        uint32_t ck;
        if (canon_d4(p->t[i].key, &ck)) sp_add_term(&out, ck, &p->t[i].val);
    }
    return out;
}

static int cmp_moms_2d(const void *pa, const void *pb) {
    uint32_t x = *(const uint32_t *)pa;
    uint32_t y = *(const uint32_t *)pb;
    uint32_t wx = wdeg_2d(x), wy = wdeg_2d(y);
    if (wx != wy) return (wx < wy) ? -1 : 1;
    uint32_t dx = k2_c(x) + k2_d(x), dy = k2_c(y) + k2_d(y);
    if (dx != dy) return (dx < dy) ? -1 : 1;
    return (x < y) ? -1 : (x > y ? 1 : 0);
}

static int find_mom_2d(const uint32_t *moms, size_t nv, uint32_t key) {
    size_t lo = 0, hi = nv;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int c = cmp_moms_2d(&moms[mid], &key);
        if (c < 0) lo = mid + 1;
        else if (c > 0) hi = mid;
        else return (int)mid;
    }
    return -1;
}

static size_t filter_comm_2d(const SparsePoly *H, SparsePoly *ops, size_t nops) {
    typedef struct { uint32_t lead; SparsePoly row; } Piv;
    Piv *pivs = NULL;
    size_t npivs = 0, cap = 0;
    size_t kept = 0;
    BigRat one, inv, fac;
    br_init(&one); br_init(&inv); br_init(&fac);
    br_set_i64(&one, 1, 1);

    for (size_t i = 0; i < nops; i++) {
        SparsePoly vec = p2_comm(H, &ops[i]);
        bool indep = false;
        while (vec.len > 0) {
            uint32_t lead = vec.t[0].key;
            size_t found = npivs;
            for (size_t p = 0; p < npivs; p++) {
                if (pivs[p].lead == lead) { found = p; break; }
            }
            if (found < npivs) {
                br_copy(&fac, &vec.t[0].val);
                bi_neg(&fac.num);
                sp_axpy(&vec, &pivs[found].row, &fac);
            } else {
                br_div(&inv, &one, &vec.t[0].val);
                sp_scale(&vec, &inv);
                if (npivs == cap) {
                    cap = cap ? cap * 2 : 16;
                    pivs = (Piv *)xrealloc(pivs, cap * sizeof(Piv));
                }
                pivs[npivs].lead = lead;
                pivs[npivs].row = vec;
                vec.t = NULL; vec.len = 0; vec.cap = 0;
                npivs++;
                indep = true;
                break;
            }
        }
        sp_free(&vec);
        if (indep) {
            if (kept != i) {
                ops[kept] = ops[i];
                ops[i].t = NULL; ops[i].len = 0; ops[i].cap = 0;
            }
            kept++;
        } else {
            sp_free(&ops[i]);
        }
    }
    for (size_t p = 0; p < npivs; p++) sp_free(&pivs[p].row);
    free(pivs);
    br_free(&one); br_free(&inv); br_free(&fac);
    return kept;
}

static KmsProblem build_2d_kms_d4_exact(const BigRat *m2, const BigRat *g, size_t LM, size_t LK) {
    SparsePoly H;
    sp_init(&H);
    BigRat neg1, one;
    br_init(&neg1); br_init(&one);
    br_set_i64(&neg1, -1, 1);
    br_set_i64(&one, 1, 1);
    sp_add_term(&H, key2d(0, 0, 2, 0), &neg1);
    sp_add_term(&H, key2d(0, 0, 0, 2), &neg1);
    sp_add_term(&H, key2d(2, 2, 0, 0), g);
    if (!br_is_zero(m2)) {
        sp_add_term(&H, key2d(2, 0, 0, 0), m2);
        sp_add_term(&H, key2d(0, 2, 0, 0), m2);
    }

    typedef struct { char name[16]; bool is_K; SparsePoly *ops; size_t nops; } Raw2D;
    Raw2D rblks[10];
    size_t nrblks = 0;
    size_t max_ws[2] = { LM, LK };
    for (int kind = 0; kind < 2; kind++) {
        size_t mw = max_ws[kind];
        uint32_t *par_ops[3] = { NULL, NULL, NULL };
        size_t par_n[3] = { 0, 0, 0 }, par_c[3] = { 0, 0, 0 };
        for (size_t a = 0; a <= mw; a++) {
            for (size_t b = 0; b <= mw - a; b++) {
                for (size_t c = 0; c <= (mw - a - b) / 2; c++) {
                    for (size_t d = 0; d <= (mw - a - b - 2 * c) / 2; d++) {
                        uint32_t px = (uint32_t)((a + c) & 1u);
                        uint32_t py = (uint32_t)((b + d) & 1u);
                        int bucket = -1;
                        if (px == 0 && py == 0) bucket = 0;
                        else if (px == 1 && py == 0) bucket = 1;
                        else if (px == 1 && py == 1) bucket = 2;
                        if (bucket >= 0) {
                            if (par_n[bucket] == par_c[bucket]) {
                                par_c[bucket] = par_c[bucket] ? par_c[bucket] * 2 : 32;
                                par_ops[bucket] = (uint32_t *)xrealloc(par_ops[bucket], par_c[bucket] * sizeof(uint32_t));
                            }
                            par_ops[bucket][par_n[bucket]++] = key2d((uint32_t)a, (uint32_t)b, (uint32_t)c, (uint32_t)d);
                        }
                    }
                }
            }
        }
        const char *pfx = (kind == 0) ? "M" : "K";
        int b_ids[2] = { 0, 2 };
        const char *ns[2] = { "A1", "B2" };
        const char *na[2] = { "B1", "A2" };
        for (int p = 0; p < 2; p++) {
            int bi = b_ids[p];
            size_t cnt = par_n[bi];
            uint32_t *seen_lo = (uint32_t *)xmalloc((cnt ? cnt : 1) * sizeof(uint32_t));
            uint32_t *seen_hi = (uint32_t *)xmalloc((cnt ? cnt : 1) * sizeof(uint32_t));
            size_t nseen = 0;
            SparsePoly *sym_ops = (SparsePoly *)xcalloc(cnt ? cnt : 1, sizeof(SparsePoly));
            SparsePoly *anti_ops = (SparsePoly *)xcalloc(cnt ? cnt : 1, sizeof(SparsePoly));
            size_t nsym = 0, nanti = 0;
            for (size_t i = 0; i < cnt; i++) {
                uint32_t op = par_ops[bi][i];
                uint32_t sw = key2d(k2_b(op), k2_a(op), k2_d(op), k2_c(op));
                uint32_t lo = (op <= sw) ? op : sw;
                uint32_t hi = (op <= sw) ? sw : op;
                bool dup = false;
                for (size_t s = 0; s < nseen; s++) {
                    if (seen_lo[s] == lo && seen_hi[s] == hi) { dup = true; break; }
                }
                if (dup) continue;
                seen_lo[nseen] = lo; seen_hi[nseen] = hi; nseen++;
                if (op == sw) {
                    sp_init(&sym_ops[nsym]);
                    sp_add_term(&sym_ops[nsym], op, &one);
                    nsym++;
                } else {
                    sp_init(&sym_ops[nsym]);
                    sp_add_term(&sym_ops[nsym], op, &one);
                    sp_add_term(&sym_ops[nsym], sw, &one);
                    nsym++;
                    sp_init(&anti_ops[nanti]);
                    sp_add_term(&anti_ops[nanti], op, &one);
                    sp_add_term(&anti_ops[nanti], sw, &neg1);
                    nanti++;
                }
            }
            free(seen_lo); free(seen_hi);
            if (kind == 1) {
                nsym = filter_comm_2d(&H, sym_ops, nsym);
                nanti = filter_comm_2d(&H, anti_ops, nanti);
            }
            if (nsym > 0) {
                snprintf(rblks[nrblks].name, sizeof(rblks[nrblks].name), "%s_%s", pfx, ns[p]);
                rblks[nrblks].is_K = (kind == 1);
                rblks[nrblks].ops = sym_ops;
                rblks[nrblks].nops = nsym;
                nrblks++;
            } else {
                free(sym_ops);
            }
            if (nanti > 0) {
                snprintf(rblks[nrblks].name, sizeof(rblks[nrblks].name), "%s_%s", pfx, na[p]);
                rblks[nrblks].is_K = (kind == 1);
                rblks[nrblks].ops = anti_ops;
                rblks[nrblks].nops = nanti;
                nrblks++;
            } else {
                free(anti_ops);
            }
        }
        /* E_x bucket (1, 0) */
        if (par_n[1] > 0) {
            size_t cnt = par_n[1];
            SparsePoly *ex_ops = (SparsePoly *)xcalloc(cnt, sizeof(SparsePoly));
            for (size_t i = 0; i < cnt; i++) {
                sp_init(&ex_ops[i]);
                sp_add_term(&ex_ops[i], par_ops[1][i], &one);
            }
            if (kind == 1) cnt = filter_comm_2d(&H, ex_ops, cnt);
            if (cnt > 0) {
                snprintf(rblks[nrblks].name, sizeof(rblks[nrblks].name), "%s_E_x", pfx);
                rblks[nrblks].is_K = (kind == 1);
                rblks[nrblks].ops = ex_ops;
                rblks[nrblks].nops = cnt;
                nrblks++;
            } else {
                free(ex_ops);
            }
        }
        for (int b = 0; b < 3; b++) free(par_ops[b]);
    }

    size_t max_w = 2 * LM;
    if (2 * LK + 2 > max_w) max_w = 2 * LK + 2;
    if (4 > max_w) max_w = 4;

    /* Enumerate and deduplicate D4 moments */
    uint32_t *moms = NULL;
    size_t nv = 0, mcap = 0;
    for (size_t a = 0; a <= max_w; a++) {
        for (size_t b = 0; b <= max_w - a; b++) {
            for (size_t c = 0; c <= (max_w - a - b) / 2; c++) {
                for (size_t d = 0; d <= (max_w - a - b - 2 * c) / 2; d++) {
                    uint32_t ck;
                    if (canon_d4(key2d((uint32_t)a, (uint32_t)b, (uint32_t)c, (uint32_t)d), &ck)) {
                        if (nv == mcap) {
                            mcap = mcap ? mcap * 2 : 256;
                            moms = (uint32_t *)xrealloc(moms, mcap * sizeof(uint32_t));
                        }
                        moms[nv++] = ck;
                    }
                }
            }
        }
    }
    qsort(moms, nv, sizeof(uint32_t), cmp_moms_2d);
    /* deduplicate in place */
    size_t u = 0;
    for (size_t i = 0; i < nv; i++) {
        if (i == 0 || moms[i] != moms[i - 1]) moms[u++] = moms[i];
    }
    nv = u;

    size_t eq_cap = nv + 2048;
    SparseEq *eqs = (SparseEq *)xcalloc(eq_cap, sizeof(SparseEq));
    size_t neqs = 0;

    /* <1> = 1 */
    sp_init(&eqs[neqs].row);
    sp_add_term(&eqs[neqs].row, (uint32_t)find_mom_2d(moms, nv, key2d(0, 0, 0, 0)), &one);
    br_init(&eqs[neqs].rhs);
    br_set_i64(&eqs[neqs].rhs, 1, 1);
    neqs++;

    /* Reality */
    for (size_t i = 0; i < nv; i++) {
        SparsePoly mp;
        sp_init(&mp);
        sp_add_term(&mp, moms[i], &one);
        SparsePoly dg0 = p2_dag(&mp);
        sp_free(&mp);
        SparsePoly dg = reduce_d4(&dg0);
        sp_free(&dg0);
        SparsePoly row;
        sp_init(&row);
        for (size_t t = 0; t < dg.len; t++) {
            int idx = find_mom_2d(moms, nv, dg.t[t].key);
            if (idx >= 0) sp_add_term(&row, (uint32_t)idx, &dg.t[t].val);
        }
        sp_free(&dg);
        sp_add_term(&row, (uint32_t)i, &neg1);
        if (row.len > 0) {
            if (neqs == eq_cap) {
                eq_cap *= 2;
                eqs = (SparseEq *)xrealloc(eqs, eq_cap * sizeof(SparseEq));
            }
            eqs[neqs].row = row;
            br_init(&eqs[neqs].rhs);
            neqs++;
        } else {
            sp_free(&row);
        }
    }

    /* Heisenberg <[H, O]> = 0 */
    for (size_t a = 0; a < max_w; a++) {
        for (size_t b = 0; b < max_w - a; b++) {
            for (size_t c = 0; c <= (max_w - 1 - a - b) / 2; c++) {
                for (size_t d = 0; d <= (max_w - 1 - a - b - 2 * c) / 2; d++) {
                    SparsePoly O;
                    sp_init(&O);
                    sp_add_term(&O, key2d((uint32_t)a, (uint32_t)b, (uint32_t)c, (uint32_t)d), &one);
                    SparsePoly cm = p2_comm(&H, &O);
                    sp_free(&O);
                    SparsePoly red = reduce_d4(&cm);
                    sp_free(&cm);
                    bool all_in = true;
                    SparsePoly row;
                    sp_init(&row);
                    for (size_t t = 0; t < red.len; t++) {
                        int idx = find_mom_2d(moms, nv, red.t[t].key);
                        if (idx < 0) { all_in = false; break; }
                        sp_add_term(&row, (uint32_t)idx, &red.t[t].val);
                    }
                    sp_free(&red);
                    if (all_in && row.len > 0) {
                        if (neqs == eq_cap) {
                            eq_cap *= 2;
                            eqs = (SparseEq *)xrealloc(eqs, eq_cap * sizeof(SparseEq));
                        }
                        eqs[neqs].row = row;
                        br_init(&eqs[neqs].rhs);
                        neqs++;
                    } else {
                        sp_free(&row);
                    }
                }
            }
        }
    }

    AffineMap am = solve_sparse_rref_reversed(eqs, neqs, nv);
    for (size_t e = 0; e < neqs; e++) { sp_free(&eqs[e].row); br_free(&eqs[e].rhs); }
    free(eqs);

    size_t r_all = am.r_free;
    BigRat H0, prod;
    br_init(&H0); br_init(&prod);
    BigRat *Hc_all = (BigRat *)xmalloc((r_all ? r_all : 1) * sizeof(BigRat));
    for (size_t k = 0; k < r_all; k++) br_init(&Hc_all[k]);

    SparsePoly Hred = reduce_d4(&H);
    for (size_t t = 0; t < Hred.len; t++) {
        int idx = find_mom_2d(moms, nv, Hred.t[t].key);
        if (idx < 0) die("2D H moment out of range");
        br_mul(&prod, &Hred.t[t].val, &am.mc[idx]);
        br_add(&H0, &H0, &prod);
        for (size_t j = 0; j < am.mv[idx].len; j++) {
            br_mul(&prod, &Hred.t[t].val, &am.mv[idx].t[j].val);
            size_t fk = am.mv[idx].t[j].key;
            br_add(&Hc_all[fk], &Hc_all[fk], &prod);
        }
    }
    sp_free(&Hred);

    KmsBlock *raw_blks = (KmsBlock *)xcalloc(nrblks, sizeof(KmsBlock));
    for (size_t bi = 0; bi < nrblks; bi++) {
        size_t nb = rblks[bi].nops;
        raw_blks[bi].name = xstrdup(rblks[bi].name);
        raw_blks[bi].nb = nb;
        raw_blks[bi].M0 = rm_alloc(nb);
        raw_blks[bi].Mk = (RatMat *)xmalloc((r_all ? r_all : 1) * sizeof(RatMat));
        for (size_t k = 0; k < r_all; k++) raw_blks[bi].Mk[k] = rm_alloc(nb);

        SparsePoly *dags = (SparsePoly *)xmalloc((nb ? nb : 1) * sizeof(SparsePoly));
        SparsePoly *rhs_ops = (SparsePoly *)xmalloc((nb ? nb : 1) * sizeof(SparsePoly));
        for (size_t i = 0; i < nb; i++) {
            dags[i] = p2_dag(&rblks[bi].ops[i]);
            if (rblks[bi].is_K) rhs_ops[i] = p2_comm(&H, &rblks[bi].ops[i]);
            else { sp_init(&rhs_ops[i]); sp_copy(&rhs_ops[i], &rblks[bi].ops[i]); }
        }
        for (size_t i = 0; i < nb; i++) {
            for (size_t j = i; j < nb; j++) {
                SparsePoly pr0 = p2_mul(&dags[i], &rhs_ops[j]);
                SparsePoly pr = reduce_d4(&pr0);
                sp_free(&pr0);
                BigRat c0;
                br_init(&c0);
                for (size_t t = 0; t < pr.len; t++) {
                    int idx = find_mom_2d(moms, nv, pr.t[t].key);
                    if (idx < 0) die("2D block moment out of range");
                    br_mul(&prod, &pr.t[t].val, &am.mc[idx]);
                    br_add(&c0, &c0, &prod);
                    for (size_t m_i = 0; m_i < am.mv[idx].len; m_i++) {
                        br_mul(&prod, &pr.t[t].val, &am.mv[idx].t[m_i].val);
                        size_t fk = am.mv[idx].t[m_i].key;
                        br_add(rm_at(&raw_blks[bi].Mk[fk], i, j), rm_cat(&raw_blks[bi].Mk[fk], i, j), &prod);
                    }
                }
                br_copy(rm_at(&raw_blks[bi].M0, i, j), &c0);
                br_copy(rm_at(&raw_blks[bi].M0, j, i), &c0);
                for (size_t k = 0; k < r_all; k++) {
                    br_copy(rm_at(&raw_blks[bi].Mk[k], j, i), rm_cat(&raw_blks[bi].Mk[k], i, j));
                }
                br_free(&c0);
                sp_free(&pr);
            }
        }
        for (size_t i = 0; i < nb; i++) {
            sp_free(&dags[i]);
            sp_free(&rhs_ops[i]);
            sp_free(&rblks[bi].ops[i]);
        }
        free(dags);
        free(rhs_ops);
        free(rblks[bi].ops);
    }

    size_t *u_idx = (size_t *)xmalloc((r_all ? r_all : 1) * sizeof(size_t));
    size_t r_act = 0;
    for (size_t k = 0; k < r_all; k++) {
        bool used = !br_is_zero(&Hc_all[k]);
        for (size_t bi = 0; bi < nrblks && !used; bi++) {
            size_t nb = raw_blks[bi].nb;
            for (size_t i = 0; i < nb * nb; i++) {
                if (!br_is_zero(&raw_blks[bi].Mk[k].a[i])) { used = true; break; }
            }
        }
        if (used) u_idx[r_act++] = k;
    }

    KmsProblem prob;
    prob.r = r_act;
    prob.free_moms = (uint32_t *)xmalloc((r_act ? r_act : 1) * sizeof(uint32_t));
    prob.H0 = H0;
    prob.Hc = (BigRat *)xmalloc((r_act ? r_act : 1) * sizeof(BigRat));
    for (size_t i = 0; i < r_act; i++) {
        prob.free_moms[i] = moms[am.free_orig[u_idx[i]]];
        br_init(&prob.Hc[i]);
        br_copy(&prob.Hc[i], &Hc_all[u_idx[i]]);
    }
    prob.nblocks = nrblks;
    prob.blocks = (KmsBlock *)xcalloc(nrblks, sizeof(KmsBlock));
    for (size_t bi = 0; bi < nrblks; bi++) {
        prob.blocks[bi].name = raw_blks[bi].name;
        prob.blocks[bi].nb = raw_blks[bi].nb;
        prob.blocks[bi].M0 = raw_blks[bi].M0;
        prob.blocks[bi].Mk = (RatMat *)xmalloc((r_act ? r_act : 1) * sizeof(RatMat));
        for (size_t i = 0; i < r_act; i++) {
            size_t k = u_idx[i];
            prob.blocks[bi].Mk[i] = raw_blks[bi].Mk[k];
            raw_blks[bi].Mk[k].a = NULL;
            raw_blks[bi].Mk[k].n = 0;
        }
        for (size_t k = 0; k < r_all; k++) rm_free(&raw_blks[bi].Mk[k]);
        free(raw_blks[bi].Mk);
    }
    free(raw_blks);
    for (size_t k = 0; k < r_all; k++) br_free(&Hc_all[k]);
    free(Hc_all);
    free(u_idx);
    affine_free(&am, nv);
    free(moms);
    sp_free(&H);
    br_free(&neg1); br_free(&one); br_free(&prod);
    return prob;
}

static size_t exact_diagonal_facial_reduce(KmsProblem *prob) {
    size_t dropped_steps = 0;
    for (;;) {
        size_t found_k = prob->r;
        for (size_t k = 0; k < prob->r; k++) {
            if (!br_is_zero(&prob->Hc[k])) continue;
            bool ok_diag = true;
            bool has_pos = false;
            for (size_t bi = 0; bi < prob->nblocks && ok_diag; bi++) {
                size_t nb = prob->blocks[bi].nb;
                const RatMat *mat = &prob->blocks[bi].Mk[k];
                for (size_t i = 0; i < nb && ok_diag; i++) {
                    for (size_t j = 0; j < nb; j++) {
                        int sg = br_sign(rm_cat(mat, i, j));
                        if (sg != 0) {
                            if (i != j || sg < 0) { ok_diag = false; break; }
                            has_pos = true;
                        }
                    }
                }
            }
            if (ok_diag && has_pos) {
                found_k = k;
                break;
            }
        }
        if (found_k == prob->r) break;
        dropped_steps++;

        /* Drop indices where Mk[found_k][i,i] > 0 in each block */
        for (size_t bi = 0; bi < prob->nblocks; bi++) {
            size_t nb = prob->blocks[bi].nb;
            bool *drop = (bool *)xcalloc(nb ? nb : 1, sizeof(bool));
            size_t keep_n = 0;
            for (size_t i = 0; i < nb; i++) {
                if (br_sign(rm_cat(&prob->blocks[bi].Mk[found_k], i, i)) > 0) drop[i] = true;
                else keep_n++;
            }
            if (keep_n < nb) {
                size_t *keep = (size_t *)xmalloc((keep_n ? keep_n : 1) * sizeof(size_t));
                size_t pos = 0;
                for (size_t i = 0; i < nb; i++) if (!drop[i]) keep[pos++] = i;
                RatMat nM0 = rm_alloc(keep_n);
                for (size_t i = 0; i < keep_n; i++)
                    for (size_t j = 0; j < keep_n; j++)
                        br_copy(rm_at(&nM0, i, j), rm_cat(&prob->blocks[bi].M0, keep[i], keep[j]));
                rm_free(&prob->blocks[bi].M0);
                prob->blocks[bi].M0 = nM0;
                for (size_t k = 0; k < prob->r; k++) {
                    RatMat nMk = rm_alloc(keep_n);
                    for (size_t i = 0; i < keep_n; i++)
                        for (size_t j = 0; j < keep_n; j++)
                            br_copy(rm_at(&nMk, i, j), rm_cat(&prob->blocks[bi].Mk[k], keep[i], keep[j]));
                    rm_free(&prob->blocks[bi].Mk[k]);
                    prob->blocks[bi].Mk[k] = nMk;
                }
                prob->blocks[bi].nb = keep_n;
                free(keep);
            }
            free(drop);
        }

        /* Re-filter active free variables */
        size_t *u_idx = (size_t *)xmalloc((prob->r ? prob->r : 1) * sizeof(size_t));
        size_t r_act = 0;
        for (size_t k = 0; k < prob->r; k++) {
            bool used = !br_is_zero(&prob->Hc[k]);
            for (size_t bi = 0; bi < prob->nblocks && !used; bi++) {
                size_t nb = prob->blocks[bi].nb;
                for (size_t i = 0; i < nb * nb; i++) {
                    if (!br_is_zero(&prob->blocks[bi].Mk[k].a[i])) { used = true; break; }
                }
            }
            if (used) u_idx[r_act++] = k;
        }
        uint32_t *nfm = (uint32_t *)xmalloc((r_act ? r_act : 1) * sizeof(uint32_t));
        BigRat *nHc = (BigRat *)xmalloc((r_act ? r_act : 1) * sizeof(BigRat));
        for (size_t i = 0; i < r_act; i++) {
            nfm[i] = prob->free_moms[u_idx[i]];
            br_init(&nHc[i]);
            br_copy(&nHc[i], &prob->Hc[u_idx[i]]);
        }
        for (size_t k = 0; k < prob->r; k++) br_free(&prob->Hc[k]);
        free(prob->Hc);
        free(prob->free_moms);
        prob->free_moms = nfm;
        prob->Hc = nHc;

        for (size_t bi = 0; bi < prob->nblocks; bi++) {
            RatMat *nMk = (RatMat *)xmalloc((r_act ? r_act : 1) * sizeof(RatMat));
            for (size_t i = 0; i < r_act; i++) {
                size_t k = u_idx[i];
                nMk[i] = prob->blocks[bi].Mk[k];
                prob->blocks[bi].Mk[k].a = NULL;
                prob->blocks[bi].Mk[k].n = 0;
            }
            for (size_t k = 0; k < prob->r; k++) rm_free(&prob->blocks[bi].Mk[k]);
            free(prob->blocks[bi].Mk);
            prob->blocks[bi].Mk = nMk;
        }
        prob->r = r_act;
        free(u_idx);
    }
    return dropped_steps;
}

static RatMat unpack_lower_tri(size_t nb, const JsonVal *arr) {
    size_t expected = nb * (nb + 1) / 2;
    if (!arr || arr->type != J_ARR || arr->len != expected) die("Lower-triangular entry count mismatch");
    RatMat C = rm_alloc(nb);
    size_t pos = 0;
    for (size_t i = 0; i < nb; i++) {
        for (size_t j = 0; j <= i; j++) {
            br_parse_str(rm_at(&C, i, j), j_str(arr->arr[pos++]));
            if (i == j && br_sign(rm_cat(&C, i, j)) <= 0) {
                die("Non-positive diagonal in triangular congruence C");
            }
        }
    }
    return C;
}

static RatMat unpack_sym_upper(size_t nb, const JsonVal *arr) {
    size_t expected = nb * (nb + 1) / 2;
    if (!arr || arr->type != J_ARR || arr->len != expected) die("Upper-triangular symmetric entry count mismatch");
    RatMat Y = rm_alloc(nb);
    size_t pos = 0;
    for (size_t i = 0; i < nb; i++) {
        for (size_t j = i; j < nb; j++) {
            br_parse_str(rm_at(&Y, i, j), j_str(arr->arr[pos++]));
            br_copy(rm_at(&Y, j, i), rm_cat(&Y, i, j));
        }
    }
    return Y;
}

static void verify_kms_dual_cert_json(const JsonVal *cert, BigRat *E_lo_out) {
    int64_t dim = j_i64(j_req(cert, "dim"));
    int64_t LM = j_i64(j_req(cert, "LM"));
    int64_t LK = j_i64(j_req(cert, "LK"));
    KmsProblem prob;
    size_t dropped = 0;
    if (dim == 1) {
        BigRat mu, g;
        br_init(&mu); br_init(&g);
        br_parse_str(&mu, j_str(j_req(cert, "mu")));
        br_parse_str(&g, j_str(j_req(cert, "g")));
        prob = build_1d_kms_exact(&mu, &g, (size_t)LM, (size_t)LK);
        br_free(&mu); br_free(&g);
    } else if (dim == 2) {
        BigRat m2, g;
        br_init(&m2); br_init(&g);
        br_parse_str(&m2, j_str(j_req(cert, "m2")));
        br_parse_str(&g, j_str(j_req(cert, "g")));
        prob = build_2d_kms_d4_exact(&m2, &g, (size_t)LM, (size_t)LK);
        const JsonVal *fr = j_get(cert, "facial_reduce");
        if (fr && j_bool(fr)) dropped = exact_diagonal_facial_reduce(&prob);
        br_free(&m2); br_free(&g);
    } else {
        die("Unsupported KMS dimension");
    }

    if ((int64_t)prob.r != j_i64(j_req(cert, "r"))) die("Free-moment count mismatch");
    const JsonVal *fdr = j_get(cert, "facial_dropped_rays");
    size_t cert_dropped = (fdr && fdr->type == J_ARR) ? fdr->len : 0;
    if (dropped != cert_dropped) die("Facial reduction step count mismatch");

    const JsonVal *cblocks = j_req(cert, "blocks");
    if (cblocks->type != J_ARR || cblocks->len != prob.nblocks) die("Block count mismatch");

    RatMat *Y_list = (RatMat *)xmalloc(prob.nblocks * sizeof(RatMat));
    RatMat *tM0 = (RatMat *)xmalloc(prob.nblocks * sizeof(RatMat));
    RatMat **tMk = (RatMat **)xmalloc(prob.nblocks * sizeof(RatMat *));
    for (size_t bi = 0; bi < prob.nblocks; bi++) {
        const JsonVal *cb = cblocks->arr[bi];
        if (strcmp(j_str(j_req(cb, "name")), prob.blocks[bi].name) != 0) die("Block name mismatch");
        if ((size_t)j_i64(j_req(cb, "size")) != prob.blocks[bi].nb) die("Block size mismatch");
        size_t nb = prob.blocks[bi].nb;
        RatMat Cq = unpack_lower_tri(nb, j_req(cb, "C_lower"));
        Y_list[bi] = unpack_sym_upper(nb, j_req(cb, "Ytilde_upper"));
        if (!rm_exact_ldlt_pd(&Y_list[bi])) die("Block failed exact rational LDL^T strict PD");
        tM0[bi] = rm_congruence(&Cq, &prob.blocks[bi].M0);
        tMk[bi] = (RatMat *)xmalloc((prob.r ? prob.r : 1) * sizeof(RatMat));
        for (size_t k = 0; k < prob.r; k++) {
            tMk[bi][k] = rm_congruence(&Cq, &prob.blocks[bi].Mk[k]);
        }
        rm_free(&Cq);
    }

    BigRat lhs, term, sum0, expected;
    br_init(&lhs); br_init(&term); br_init(&sum0); br_init(&expected);
    for (size_t k = 0; k < prob.r; k++) {
        br_set_i64(&lhs, 0, 1);
        for (size_t bi = 0; bi < prob.nblocks; bi++) {
            rm_inner(&term, &Y_list[bi], &tMk[bi][k]);
            br_add(&lhs, &lhs, &term);
        }
        if (!br_eq(&lhs, &prob.Hc[k])) die("Exact dual equality failed");
    }

    br_set_i64(&sum0, 0, 1);
    for (size_t bi = 0; bi < prob.nblocks; bi++) {
        rm_inner(&term, &Y_list[bi], &tM0[bi]);
        br_add(&sum0, &sum0, &term);
    }
    br_sub(E_lo_out, &prob.H0, &sum0);
    br_parse_str(&expected, j_str(j_req(cert, "E_lo")));
    if (!br_eq(E_lo_out, &expected)) die("Dual E_lo mismatch");

    for (size_t bi = 0; bi < prob.nblocks; bi++) {
        rm_free(&Y_list[bi]);
        rm_free(&tM0[bi]);
        for (size_t k = 0; k < prob.r; k++) rm_free(&tMk[bi][k]);
        free(tMk[bi]);
    }
    free(Y_list); free(tM0); free(tMk);
    br_free(&lhs); br_free(&term); br_free(&sum0); br_free(&expected);
    kms_free(&prob);
}

static void verify_2d_hermite_rr_cert_json(const JsonVal *cert, BigRat *E_hi_out) {
    BigRat m2, g, omega, expected;
    br_init(&m2); br_init(&g); br_init(&omega); br_init(&expected);
    br_parse_str(&m2, j_str(j_req(cert, "m2")));
    br_parse_str(&g, j_str(j_req(cert, "g")));
    br_parse_str(&omega, j_str(j_req(cert, "omega")));
    int64_t D_max = j_i64(j_req(cert, "D_max"));
    if (D_max < 0 || br_sign(&m2) < 0 || br_sign(&g) <= 0 || br_sign(&omega) <= 0) {
        die("Invalid 2D Hermite RR parameters");
    }
    size_t N_even = (size_t)(D_max + 1);
    size_t N_fact = 2 * N_even + 6;
    BigInt *fact = (BigInt *)xmalloc((N_fact + 2) * sizeof(BigInt));
    for (size_t k = 0; k <= N_fact + 1; k++) bi_init(&fact[k]);
    bi_set_u64(&fact[0], 1);
    for (size_t k = 1; k <= N_fact + 1; k++) {
        bi_copy(&fact[k], &fact[k - 1]);
        bi_mul_u32(&fact[k], (uint32_t)k);
    }

    BigRat *scales = (BigRat *)xmalloc(N_even * sizeof(BigRat));
    BigRat *S1 = (BigRat *)xmalloc(N_even * sizeof(BigRat));
    BigInt rint, one_bi, sh_bi;
    bi_init(&rint); bi_init(&one_bi); bi_init(&sh_bi);
    bi_set_u64(&one_bi, 1);
    BigRat f_q;
    br_init(&f_q);
    for (size_t k = 0; k < N_even; k++) {
        size_t n = 2 * k;
        br_init(&scales[k]);
        bi_isqrt(&rint, &fact[n]);
        size_t shift = bi_bitlen(&rint) - 1;
        bi_shl(&sh_bi, &one_bi, shift);
        bi_set_u64(&scales[k].num, 1);
        bi_copy(&scales[k].den, &sh_bi);
        br_normalize(&scales[k]);

        br_init(&S1[k]);
        bi_copy(&f_q.num, &fact[n]); bi_set_u64(&f_q.den, 1);
        br_mul(&S1[k], &f_q, &scales[k]);
        br_mul(&S1[k], &S1[k], &scales[k]);
    }
    bi_free(&rint); bi_free(&one_bi); bi_free(&sh_bi);

    RatMat X2 = rm_alloc(N_even);
    RatMat P2 = rm_alloc(N_even);
    RatMat A1 = rm_alloc(N_even);
    BigRat half, two, c_x2, c_p2, coeff, prod;
    br_init(&half); br_init(&two); br_init(&c_x2); br_init(&c_p2); br_init(&coeff); br_init(&prod);
    br_set_i64(&half, 1, 2);
    br_set_i64(&two, 2, 1);
    br_div(&c_x2, &half, &omega);
    br_div(&c_p2, &omega, &two);

    for (size_t j = 0; j < N_even; j++) {
        size_t nj = 2 * j;
        for (size_t i = 0; i < N_even; i++) {
            size_t ni = 2 * i;
            BigRat xv, pv;
            br_init(&xv); br_init(&pv);
            if (ni == nj + 2) {
                br_copy(&xv, &scales[j]);
                br_copy(&pv, &scales[j]); bi_neg(&pv.num);
            } else if (ni == nj) {
                br_set_i64(&coeff, (int64_t)(2 * nj + 1), 1);
                br_mul(&xv, &scales[j], &coeff);
                br_copy(&pv, &xv);
            } else if (nj >= 2 && ni == nj - 2) {
                br_set_i64(&coeff, (int64_t)(nj * (nj - 1)), 1);
                br_mul(&xv, &scales[j], &coeff);
                br_copy(&pv, &xv); bi_neg(&pv.num);
            }
            if (!br_is_zero(&xv)) {
                bi_copy(&f_q.num, &fact[ni]); bi_set_u64(&f_q.den, 1);
                br_mul(&prod, &c_x2, &scales[i]);
                br_mul(&prod, &prod, &f_q);
                br_mul(rm_at(&X2, i, j), &prod, &xv);

                br_mul(&prod, &c_p2, &scales[i]);
                br_mul(&prod, &prod, &f_q);
                br_mul(rm_at(&P2, i, j), &prod, &pv);
            }
            br_free(&xv); br_free(&pv);
        }
    }
    for (size_t i = 0; i < N_even; i++) {
        for (size_t j = 0; j < N_even; j++) {
            br_mul(&prod, &m2, rm_cat(&X2, i, j));
            br_add(rm_at(&A1, i, j), rm_cat(&P2, i, j), &prod);
        }
    }

    /* Pairs (i, j) with 0 <= i <= j and i + j <= D_max */
    size_t max_pairs = N_even * N_even;
    size_t *pa = (size_t *)xmalloc(max_pairs * sizeof(size_t));
    size_t *pb = (size_t *)xmalloc(max_pairs * sizeof(size_t));
    size_t dim = 0;
    for (size_t i = 0; i < N_even; i++) {
        for (size_t j = i; j < N_even; j++) {
            if (i + j <= (size_t)D_max) {
                pa[dim] = i;
                pb[dim] = j;
                dim++;
            }
        }
    }
    const JsonVal *tv = j_req(cert, "trial_vector");
    if (tv->type != J_ARR || tv->len != dim) die("2D RR trial_vector length mismatch");

    BigRat *S = (BigRat *)xmalloc(dim * sizeof(BigRat));
    BigRat *vq = (BigRat *)xmalloc(dim * sizeof(BigRat));
    for (size_t idx = 0; idx < dim; idx++) {
        br_init(&S[idx]);
        br_mul(&S[idx], &S1[pa[idx]], &S1[pb[idx]]);
        if (pa[idx] != pb[idx]) br_mul(&S[idx], &S[idx], &two);
        br_init(&vq[idx]);
        br_parse_str(&vq[idx], j_str(tv->arr[idx]));
    }

    BigRat num, den, term, val;
    br_init(&num); br_init(&den); br_init(&term); br_init(&val);
    for (size_t i = 0; i < dim; i++) {
        br_mul(&prod, &vq[i], &S[i]);
        br_mul(&prod, &prod, &vq[i]);
        br_add(&den, &den, &prod);
    }
    if (br_sign(&den) <= 0) die("2D RR trial vector norm must be positive");

    for (size_t idx1 = 0; idx1 < dim; idx1++) {
        if (br_is_zero(&vq[idx1])) continue;
        size_t a1 = pa[idx1], b1 = pb[idx1];
        size_t t1p[2] = { a1, b1 }, t1q[2] = { b1, a1 };
        size_t n1 = (a1 == b1) ? 1 : 2;
        for (size_t idx2 = idx1; idx2 < dim; idx2++) {
            if (br_is_zero(&vq[idx2])) continue;
            size_t a2 = pa[idx2], b2 = pb[idx2];
            size_t t2p[2] = { a2, b2 }, t2q[2] = { b2, a2 };
            size_t n2 = (a2 == b2) ? 1 : 2;
            br_set_i64(&val, 0, 1);
            for (size_t u = 0; u < n1; u++) {
                for (size_t v = 0; v < n2; v++) {
                    size_t p1 = t1p[u], q1 = t1q[u], p2 = t2p[v], q2 = t2q[v];
                    if (q1 == q2 && !br_is_zero(rm_cat(&A1, p1, p2))) {
                        br_mul(&term, rm_cat(&A1, p1, p2), &S1[q1]);
                        br_add(&val, &val, &term);
                    }
                    if (p1 == p2 && !br_is_zero(rm_cat(&A1, q1, q2))) {
                        br_mul(&term, &S1[p1], rm_cat(&A1, q1, q2));
                        br_add(&val, &val, &term);
                    }
                    if (!br_is_zero(rm_cat(&X2, p1, p2)) && !br_is_zero(rm_cat(&X2, q1, q2))) {
                        br_mul(&term, &g, rm_cat(&X2, p1, p2));
                        br_mul(&term, &term, rm_cat(&X2, q1, q2));
                        br_add(&val, &val, &term);
                    }
                }
            }
            if (!br_is_zero(&val)) {
                br_mul(&prod, &vq[idx1], &val);
                br_mul(&prod, &prod, &vq[idx2]);
                if (idx1 != idx2) br_mul(&prod, &prod, &two);
                br_add(&num, &num, &prod);
            }
        }
    }
    br_div(E_hi_out, &num, &den);
    br_parse_str(&expected, j_str(j_req(cert, "E_hi")));
    if (!br_eq(E_hi_out, &expected)) die("2D Hermite RR E_hi mismatch");

    for (size_t i = 0; i < dim; i++) { br_free(&S[i]); br_free(&vq[i]); }
    free(S); free(vq); free(pa); free(pb);
    for (size_t k = 0; k < N_even; k++) { br_free(&scales[k]); br_free(&S1[k]); }
    free(scales); free(S1);
    for (size_t k = 0; k <= N_fact + 1; k++) bi_free(&fact[k]);
    free(fact);
    rm_free(&X2); rm_free(&P2); rm_free(&A1);
    br_free(&m2); br_free(&g); br_free(&omega); br_free(&expected);
    br_free(&f_q); br_free(&half); br_free(&two); br_free(&c_x2); br_free(&c_p2);
    br_free(&coeff); br_free(&prod); br_free(&num); br_free(&den); br_free(&term); br_free(&val);
}

/* ========================================================================= */
/* Part 4: 2D D4 Tensor-Product Position-Moment Orthogonal Congruence        */
/* ========================================================================= */

typedef struct { size_t a, b; } Pair2D;

static int cmp_pair2d(const void *pa, const void *pb) {
    const Pair2D *x = (const Pair2D *)pa;
    const Pair2D *y = (const Pair2D *)pb;
    size_t sx = x->a + x->b, sy = y->a + y->b;
    if (sx != sy) return (sx < sy) ? -1 : 1;
    if (x->a != y->a) return (x->a < y->a) ? -1 : 1;
    return (x->b < y->b) ? -1 : (x->b > y->b ? 1 : 0);
}

static RatMat build_2d_d4_position_congruence(size_t D_max, const char *family, const BigRat *scale) {
    size_t K1 = 2 * D_max;
    RatMat C1;
    if (strcmp(family, "herm_dyadic") == 0) C1 = hermite_basis_1d(K1, scale, "dyadic");
    else if (strcmp(family, "herm_isqrt") == 0) C1 = hermite_basis_1d(K1, scale, "isqrt");
    else if (strcmp(family, "cheb") == 0) C1 = chebyshev_basis_1d(K1, scale);
    else die("Unknown 2D orthogonal family");

    size_t ne = D_max + 1;
    RatMat E = rm_alloc(ne);
    for (size_t p = 0; p < ne; p++)
        for (size_t q = 0; q < ne; q++)
            br_copy(rm_at(&E, p, q), rm_cat(&C1, 2 * p, 2 * q));
    rm_free(&C1);

    Pair2D *pairs = (Pair2D *)xmalloc(ne * ne * sizeof(Pair2D));
    size_t n = 0;
    for (size_t a = 0; a <= D_max; a++) {
        for (size_t b = a; b <= D_max; b++) {
            if (a + b <= D_max) {
                pairs[n].a = a;
                pairs[n].b = b;
                n++;
            }
        }
    }
    qsort(pairs, n, sizeof(Pair2D), cmp_pair2d);

    RatMat C2 = rm_alloc(n);
    BigRat two, t1, t2, val;
    br_init(&two); br_init(&t1); br_init(&t2); br_init(&val);
    br_set_i64(&two, 2, 1);

    for (size_t i = 0; i < n; i++) {
        size_t a = pairs[i].a, b = pairs[i].b;
        for (size_t j = 0; j <= i; j++) {
            size_t p = pairs[j].a, q = pairs[j].b;
            if (p + q > a + b) continue;
            if (a == b) {
                br_mul(&val, rm_cat(&E, a, p), rm_cat(&E, a, q));
            } else if (p == q) {
                br_mul(&t1, rm_cat(&E, a, p), rm_cat(&E, b, p));
                br_mul(&val, &two, &t1);
            } else {
                br_mul(&t1, rm_cat(&E, a, p), rm_cat(&E, b, q));
                br_mul(&t2, rm_cat(&E, b, p), rm_cat(&E, a, q));
                br_add(&val, &t1, &t2);
            }
            if (!br_is_zero(&val)) br_copy(rm_at(&C2, i, j), &val);
        }
        if (br_sign(rm_cat(&C2, i, i)) <= 0) die("2D congruence C2 non-positive diagonal");
    }
    br_free(&two); br_free(&t1); br_free(&t2); br_free(&val);
    rm_free(&E);
    free(pairs);
    return C2;
}

/* ========================================================================= */
/* Top-Level Verification Drivers                                            */
/* ========================================================================= */

static size_t verify_1d_samples_file(const char *path) {
    JsonVal *root = json_load_file(path);
    const JsonVal *samples = j_req(root, "exact_verify_samples");
    if (samples->type != J_ARR || samples->len != 67) die("1D sample count mismatch");
    size_t checked = 0;
    for (size_t i = 0; i < samples->len; i++) {
        const JsonVal *s = samples->arr[i];
        BigRat mu, g, E, m2, alpha, R_ch, R_le;
        br_init(&mu); br_init(&g); br_init(&E); br_init(&m2);
        br_init(&alpha); br_init(&R_ch); br_init(&R_le);
        br_parse_str(&mu, j_str(j_req(s, "mu")));
        br_parse_str(&g, j_str(j_req(s, "g")));
        size_t K = (size_t)j_i64(j_req(s, "K"));
        br_parse_str(&E, j_str(j_req(s, "E")));
        br_parse_str(&m2, j_str(j_req(s, "m2")));
        br_parse_str(&alpha, j_str(j_req(s, "herm_alpha")));
        br_parse_str(&R_ch, j_str(j_req(s, "cheb_R")));
        br_parse_str(&R_le, j_str(j_req(s, "leg_R")));
        bool expected = j_bool(j_req(s, "exact_pd"));

        BigRat *m = moments_1d_anharmonic(&E, &m2, &mu, &g, K);
        RatMat H = build_hankel_1d(m, K);
        RatMat ev, od;
        split_even_odd(&H, &ev, &od);
        bool ex_glob = rm_global_bareiss_pd(&ev).is_pd && rm_global_bareiss_pd(&od).is_pd;
        bool ex_grad = rm_graded_bareiss_pd(&ev).is_pd && rm_graded_bareiss_pd(&od).is_pd;
        rm_free(&ev); rm_free(&od);
        if (ex_glob != expected || ex_grad != expected) die("1D monomial exact PD mismatch");

        RatMat Cs[4];
        Cs[0] = hermite_basis_1d(K, &alpha, "dyadic");
        Cs[1] = hermite_basis_1d(K, &alpha, "isqrt");
        Cs[2] = chebyshev_basis_1d(K, &R_ch);
        Cs[3] = legendre_basis_1d(K, &R_le);
        for (int b = 0; b < 4; b++) {
            RatMat M = rm_congruence(&Cs[b], &H);
            split_even_odd(&M, &ev, &od);
            bool ex_b = rm_graded_bareiss_pd(&ev).is_pd && rm_graded_bareiss_pd(&od).is_pd;
            rm_free(&ev); rm_free(&od); rm_free(&M); rm_free(&Cs[b]);
            if (ex_b != expected) die("1D congruence invariance mismatch");
        }

        rm_free(&H);
        for (size_t k = 0; k <= K; k++) br_free(&m[k]);
        free(m);
        br_free(&mu); br_free(&g); br_free(&E); br_free(&m2);
        br_free(&alpha); br_free(&R_ch); br_free(&R_le);
        checked++;
    }
    json_free(root);
    return checked;
}

static int64_t timespec_diff_us(const struct timespec *t0, const struct timespec *t1) {
    int64_t ds = (int64_t)(t1->tv_sec - t0->tv_sec);
    int64_t dn = (int64_t)(t1->tv_nsec - t0->tv_nsec);
    return ds * 1000000LL + dn / 1000LL;
}

static size_t verify_1d_bareiss_file(const char *path, bool print_bench) {
    JsonVal *root = json_load_file(path);
    const JsonVal *pts = j_req(root, "ground_state_points");
    const JsonVal *rows = j_req(root, "rows");
    if (pts->type != J_ARR || pts->len != 2 || rows->type != J_ARR || rows->len != 96) die("1D benchmark point or row count mismatch");

    size_t checked = 0;
    if (print_bench) printf("C11_BAREISS_BENCH_START\n");
    for (size_t i = 0; i < rows->len; i++) {
        const JsonVal *row = rows->arr[i];
        const char *sname = j_str(j_req(row, "system"));
        const JsonVal *pt = NULL;
        for (size_t p = 0; p < pts->len; p++) {
            if (strcmp(j_str(j_req(pts->arr[p], "system")), sname) == 0) { pt = pts->arr[p]; break; }
        }
        if (!pt) die("Unknown system in bareiss benchmarks");
        BigRat mu, g, E, m2, alpha, R;
        br_init(&mu); br_init(&g); br_init(&E); br_init(&m2); br_init(&alpha); br_init(&R);
        br_parse_str(&mu, j_str(j_req(pt, "mu")));
        br_parse_str(&g, j_str(j_req(pt, "g")));
        br_parse_str(&E, j_str(j_req(pt, "E")));
        br_parse_str(&m2, j_str(j_req(pt, "m2")));
        br_parse_str(&alpha, j_str(j_req(pt, "herm_alpha")));
        br_parse_str(&R, j_str(j_req(pt, "cheb_R")));
        size_t K = (size_t)j_i64(j_req(row, "K"));
        const char *b = j_str(j_req(row, "basis"));

        BigRat *m = moments_1d_anharmonic(&E, &m2, &mu, &g, K);
        RatMat H = build_hankel_1d(m, K);
        RatMat M;
        if (strcmp(b, "mono") == 0) {
            M = H;
            H.a = NULL; H.n = 0;
        } else {
            RatMat C;
            if (strcmp(b, "herm_none") == 0) C = hermite_basis_1d(K, &alpha, "none");
            else if (strcmp(b, "herm_dyadic") == 0) C = hermite_basis_1d(K, &alpha, "dyadic");
            else if (strcmp(b, "herm_isqrt") == 0) C = hermite_basis_1d(K, &alpha, "isqrt");
            else if (strcmp(b, "cheb") == 0) C = chebyshev_basis_1d(K, &R);
            else if (strcmp(b, "leg") == 0) C = legendre_basis_1d(K, &R);
            else die("Unknown basis in bareiss benchmarks");
            M = rm_congruence(&C, &H);
            rm_free(&C);
            rm_free(&H);
        }
        RatMat ev, od;
        split_even_odd(&M, &ev, &od);

        struct timespec t0, t1, t2;
        timespec_get(&t0, TIME_UTC);
        BareissRes rg_e = rm_global_bareiss_pd(&ev);
        BareissRes rg_o = rm_global_bareiss_pd(&od);
        timespec_get(&t1, TIME_UTC);
        BareissRes rd_e = rm_graded_bareiss_pd(&ev);
        BareissRes rd_o = rm_graded_bareiss_pd(&od);
        timespec_get(&t2, TIME_UTC);

        if (!rg_e.is_pd || !rg_o.is_pd || !rd_e.is_pd || !rd_o.is_pd) {
            die("Ground-state benchmark matrix failed PD");
        }
        if ((int64_t)rg_e.scale_bits != j_i64(j_req(row, "global_lcm_bits_even")) ||
            (int64_t)rg_e.max_entry_bits != j_i64(j_req(row, "global_entry_bits_even")) ||
            (int64_t)rg_e.max_piv_bits != j_i64(j_req(row, "global_max_piv_bits_even")) ||
            (int64_t)rg_o.max_piv_bits != j_i64(j_req(row, "global_max_piv_bits_odd")) ||
            (int64_t)rd_e.scale_bits != j_i64(j_req(row, "graded_diag_bits_even")) ||
            (int64_t)rd_e.max_entry_bits != j_i64(j_req(row, "graded_entry_bits_even")) ||
            (int64_t)rd_e.max_piv_bits != j_i64(j_req(row, "graded_max_piv_bits_even")) ||
            (int64_t)rd_o.max_piv_bits != j_i64(j_req(row, "graded_max_piv_bits_odd"))) {
            die("Exact Bareiss bit-width mismatch between C11 and committed JSON");
        }
        if (print_bench) {
            printf("  %s K=%zu %s global_us=%lld graded_us=%lld glob_piv=%zu grad_piv=%zu\n",
                   sname, K, b,
                   (long long)timespec_diff_us(&t0, &t1),
                   (long long)timespec_diff_us(&t1, &t2),
                   rg_e.max_piv_bits, rd_e.max_piv_bits);
        }

        rm_free(&ev); rm_free(&od); rm_free(&M);
        for (size_t k = 0; k <= K; k++) br_free(&m[k]);
        free(m);
        br_free(&mu); br_free(&g); br_free(&E); br_free(&m2); br_free(&alpha); br_free(&R);
        checked++;
    }
    if (print_bench) printf("C11_BAREISS_BENCH_END\n");
    json_free(root);
    return checked;
}

/* Check the target equation and parity before treating a certificate as evidence for a label. */
static void require_parameters(const JsonVal *cert, const char *coefficient, int64_t value,
                               int64_t dimension, int64_t parity) {
    BigRat actual, expected, coupling, one;
    br_init(&actual); br_init(&expected); br_init(&coupling); br_init(&one);
    br_parse_str(&actual, j_str(j_req(cert, coefficient)));
    br_parse_str(&coupling, j_str(j_req(cert, "g")));
    br_set_i64(&expected, value, 1); br_set_i64(&one, 1, 1);
    bool ok = br_cmp(&actual, &expected) == 0 && br_cmp(&coupling, &one) == 0;
    if (dimension >= 0) ok = ok && j_i64(j_req(cert, "dim")) == dimension;
    if (parity >= 0) ok = ok && j_i64(j_req(cert, "parity")) == parity;
    br_free(&actual); br_free(&expected); br_free(&coupling); br_free(&one);
    if (!ok) die("Certificate parameter mismatch");
}

static void verify_1d_brackets_file(const char *path,
                                    char *q_lo_s, char *q_hi_s,
                                    char *dw_lo_s, char *dw_hi_s,
                                    char *dE_lo_s, char *dE_hi_s) {
    JsonVal *root = json_load_file(path);
    const JsonVal *q = j_req(root, "quartic_g1");
    require_parameters(j_req(q, "unconditional_kms_dual_cert"), "mu", 1, 1, -1);
    require_parameters(j_req(q, "unconditional_hermite_rr_cert"), "mu", 1, -1, 0);
    BigRat q_lo, q_hi, q_w;
    br_init(&q_lo); br_init(&q_hi); br_init(&q_w);
    verify_kms_dual_cert_json(j_req(q, "unconditional_kms_dual_cert"), &q_lo);
    verify_1d_hermite_rr_cert_json(j_req(q, "unconditional_hermite_rr_cert"), &q_hi);
    if (br_cmp(&q_lo, &q_hi) >= 0) die("quartic_g1 E_lo >= E_hi");
    br_sub(&q_w, &q_hi, &q_lo);
    char wbuf[64];
    br_to_dec12_mode(wbuf, sizeof(wbuf), &q_w, 1);
    if (strcmp(wbuf, j_str(j_req(q, "bracket_width_dec12"))) != 0) die("quartic_g1 bracket width mismatch");
    br_to_dec12_mode(q_lo_s, 64, &q_lo, -1);
    br_to_dec12_mode(q_hi_s, 64, &q_hi, 1);
    if (strcmp(q_lo_s, j_str(j_req(j_req(q, "unconditional_kms_dual_cert"), "E_lo_dec12"))) != 0) die("quartic_g1 E_lo_dec12 mismatch");
    if (strcmp(q_hi_s, j_str(j_req(j_req(q, "unconditional_hermite_rr_cert"), "E_hi_dec12"))) != 0) die("quartic_g1 E_hi_dec12 mismatch");

    const JsonVal *dw = j_req(root, "double_well_mu-5");
    require_parameters(j_req(dw, "unconditional_E0_kms_dual_cert"), "mu", -5, 1, -1);
    require_parameters(j_req(dw, "unconditional_E0_hermite_rr_cert"), "mu", -5, -1, 0);
    require_parameters(j_req(dw, "unconditional_E1_hermite_rr_cert"), "mu", -5, -1, 1);
    BigRat dw_lo, dw_hi, dw_e1_hi, dw_w;
    br_init(&dw_lo); br_init(&dw_hi); br_init(&dw_e1_hi); br_init(&dw_w);
    verify_kms_dual_cert_json(j_req(dw, "unconditional_E0_kms_dual_cert"), &dw_lo);
    verify_1d_hermite_rr_cert_json(j_req(dw, "unconditional_E0_hermite_rr_cert"), &dw_hi);
    verify_1d_hermite_rr_cert_json(j_req(dw, "unconditional_E1_hermite_rr_cert"), &dw_e1_hi);
    if (br_cmp(&dw_lo, &dw_hi) >= 0 || br_cmp(&dw_hi, &dw_e1_hi) >= 0) die("double_well ordering failed");
    br_sub(&dw_w, &dw_hi, &dw_lo);
    br_to_dec12_mode(wbuf, sizeof(wbuf), &dw_w, 1);
    if (strcmp(wbuf, j_str(j_req(dw, "E0_bracket_width_dec12"))) != 0) die("double_well width mismatch");
    br_to_dec12_mode(dw_lo_s, 64, &dw_lo, -1);
    br_to_dec12_mode(dw_hi_s, 64, &dw_hi, 1);
    if (strcmp(dw_lo_s, j_str(j_req(j_req(dw, "unconditional_E0_kms_dual_cert"), "E_lo_dec12"))) != 0) die("double_well E0 E_lo_dec12 mismatch");
    if (strcmp(dw_hi_s, j_str(j_req(j_req(dw, "unconditional_E0_hermite_rr_cert"), "E_hi_dec12"))) != 0) die("double_well E0 E_hi_dec12 mismatch");
    char dw_e1_hi_s[64];
    br_to_dec12_mode(dw_e1_hi_s, sizeof(dw_e1_hi_s), &dw_e1_hi, 1);
    if (strcmp(dw_e1_hi_s, j_str(j_req(j_req(dw, "unconditional_E1_hermite_rr_cert"), "E_hi_dec12"))) != 0) die("double_well E1 E_hi_dec12 mismatch");

    const JsonVal *isl = j_req(dw, "tunneling_K22_E1_island");
    size_t K_isl = (size_t)j_i64(j_req(isl, "K"));
    if (K_isl != 22) die("Double-well witness K mismatch");
    BigRat mu_dw, g_dw, alpha_dw;
    br_init(&mu_dw); br_init(&g_dw); br_init(&alpha_dw);
    br_set_i64(&mu_dw, -5, 1);
    br_set_i64(&g_dw, 1, 1);
    br_set_i64(&alpha_dw, 1, 1);
    RatMat C_he = hermite_basis_1d(K_isl, &alpha_dw, "dyadic");

    const JsonVal *fw = j_req(isl, "feasible_witnesses");
    if (fw->type != J_ARR || fw->len != 6) die("Double-well feasible witness count mismatch");
    for (size_t i = 0; i < fw->len; i++) {
        BigRat Ew, m2w;
        br_init(&Ew); br_init(&m2w);
        br_parse_str(&Ew, j_str(j_req(fw->arr[i], "E")));
        br_parse_str(&m2w, j_str(j_req(fw->arr[i], "m2")));
        BigRat *m = moments_1d_anharmonic(&Ew, &m2w, &mu_dw, &g_dw, K_isl);
        RatMat H = build_hankel_1d(m, K_isl);
        RatMat ev, od;
        split_even_odd(&H, &ev, &od);
        bool ok_m = rm_graded_bareiss_pd(&ev).is_pd && rm_graded_bareiss_pd(&od).is_pd;
        rm_free(&ev); rm_free(&od);
        RatMat M = rm_congruence(&C_he, &H);
        split_even_odd(&M, &ev, &od);
        bool ok_h = rm_graded_bareiss_pd(&ev).is_pd && rm_graded_bareiss_pd(&od).is_pd;
        rm_free(&ev); rm_free(&od); rm_free(&M); rm_free(&H);
        for (size_t k = 0; k <= K_isl; k++) br_free(&m[k]);
        free(m);
        br_free(&Ew); br_free(&m2w);
        if (!ok_m || !ok_h) die("Double-well E1 feasible witness failed exact Bareiss");
    }
    rm_free(&C_he);

    const JsonVal *gw = j_req(isl, "gap_ridge_infeasible_witnesses");
    if (gw->type != J_ARR || gw->len != 14) die("Double-well gap witness count mismatch");
    for (size_t i = 0; i < gw->len; i++) {
        BigRat Ew, m2w;
        br_init(&Ew); br_init(&m2w);
        br_parse_str(&Ew, j_str(j_req(gw->arr[i], "E")));
        br_parse_str(&m2w, j_str(j_req(gw->arr[i], "m2")));
        size_t Kg = (size_t)j_i64(j_req(gw->arr[i], "K"));
        if (Kg != 20) die("Double-well gap witness K mismatch");
        BigRat *m = moments_1d_anharmonic(&Ew, &m2w, &mu_dw, &g_dw, Kg);
        RatMat H = build_hankel_1d(m, Kg);
        RatMat ev, od;
        split_even_odd(&H, &ev, &od);
        bool ok = rm_graded_bareiss_pd(&ev).is_pd && rm_graded_bareiss_pd(&od).is_pd;
        rm_free(&ev); rm_free(&od); rm_free(&H);
        for (size_t k = 0; k <= Kg; k++) br_free(&m[k]);
        free(m);
        br_free(&Ew); br_free(&m2w);
        if (ok) die("Double-well tunneling gap witness unexpectedly PD");
    }

    BigRat E1_isl_lo, dE_lo, dE_hi, exp_lo, exp_hi, zero;
    br_init(&E1_isl_lo); br_init(&dE_lo); br_init(&dE_hi);
    br_init(&exp_lo); br_init(&exp_hi); br_init(&zero);
    br_parse_str(&E1_isl_lo, j_str(j_req(isl, "E1_island_lo")));
    br_sub(&dE_lo, &E1_isl_lo, &dw_hi);
    br_sub(&dE_hi, &dw_e1_hi, &dw_lo);
    br_parse_str(&exp_lo, j_str(j_req(isl, "DeltaE_bracket_lo")));
    br_parse_str(&exp_hi, j_str(j_req(isl, "DeltaE_bracket_hi")));
    if (!br_eq(&dE_lo, &exp_lo) || !br_eq(&dE_hi, &exp_hi)) die("DeltaE bracket arithmetic mismatch");
    if (br_cmp(&zero, &dE_lo) >= 0 || br_cmp(&dE_lo, &dE_hi) >= 0) die("DeltaE bracket ordering failed");
    br_to_dec12_mode(dE_lo_s, 64, &dE_lo, -1);
    br_to_dec12_mode(dE_hi_s, 64, &dE_hi, 1);
    if (strcmp(dE_lo_s, j_str(j_req(isl, "DeltaE_bracket_lo_dec12"))) != 0) die("DeltaE_bracket_lo_dec12 mismatch");
    if (strcmp(dE_hi_s, j_str(j_req(isl, "DeltaE_bracket_hi_dec12"))) != 0) die("DeltaE_bracket_hi_dec12 mismatch");
    char isl_lo_s[64], isl_hi_s[64];
    BigRat E1_isl_hi;
    br_init(&E1_isl_hi);
    br_parse_str(&E1_isl_hi, j_str(j_req(isl, "E1_island_hi")));
    br_to_dec12_mode(isl_lo_s, sizeof(isl_lo_s), &E1_isl_lo, -1);
    br_to_dec12_mode(isl_hi_s, sizeof(isl_hi_s), &E1_isl_hi, 1);
    if (strcmp(isl_lo_s, j_str(j_req(isl, "E1_island_lo_dec12"))) != 0) die("E1_island_lo_dec12 mismatch");
    if (strcmp(isl_hi_s, j_str(j_req(isl, "E1_island_hi_dec12"))) != 0) die("E1_island_hi_dec12 mismatch");
    br_free(&E1_isl_hi);

    br_free(&q_lo); br_free(&q_hi); br_free(&q_w);
    br_free(&dw_lo); br_free(&dw_hi); br_free(&dw_e1_hi); br_free(&dw_w);
    br_free(&mu_dw); br_free(&g_dw); br_free(&alpha_dw);
    br_free(&E1_isl_lo); br_free(&dE_lo); br_free(&dE_hi);
    br_free(&exp_lo); br_free(&exp_hi); br_free(&zero);
    json_free(root);
}

static void verify_2d_certs_file(const char *path,
                                 char *m_lo_s, char *m_hi_s,
                                 char *p_lo_s, char *p_hi_s) {
    JsonVal *root = json_load_file(path);
    const char *labels[2] = { "massive_YM_m1_g1", "pure_YM_m0_g1" };
    char *lo_outs[2] = { m_lo_s, p_lo_s };
    char *hi_outs[2] = { m_hi_s, p_hi_s };

    for (int s = 0; s < 2; s++) {
        const JsonVal *entry = j_req(root, labels[s]);
        const JsonVal *dcerts = j_req(entry, "unconditional_dual_certs");
        if (dcerts->type != J_ARR || dcerts->len != (s == 0 ? 2u : 1u)) die("2D dual certificate count mismatch");
        int64_t expected_m2 = s == 0 ? 1 : 0;
        require_parameters(j_req(entry, "unconditional_2d_hermite_rr_cert"), "m2", expected_m2, -1, -1);
        for (size_t i = 0; i < dcerts->len; i++)
            require_parameters(dcerts->arr[i], "m2", expected_m2, 2, -1);
        BigRat best_lo, cur_lo, E_hi, width;
        br_init(&best_lo); br_init(&cur_lo); br_init(&E_hi); br_init(&width);
        bool have_lo = false;
        for (size_t i = 0; i < dcerts->len; i++) {
            verify_kms_dual_cert_json(dcerts->arr[i], &cur_lo);
            char cur_lo_s[64];
            br_to_dec12_mode(cur_lo_s, sizeof(cur_lo_s), &cur_lo, -1);
            if (strcmp(cur_lo_s, j_str(j_req(dcerts->arr[i], "E_lo_dec12"))) != 0) die("2D YM E_lo_dec12 mismatch");
            if (!have_lo || br_cmp(&cur_lo, &best_lo) > 0) {
                br_copy(&best_lo, &cur_lo);
                have_lo = true;
            }
        }
        verify_2d_hermite_rr_cert_json(j_req(entry, "unconditional_2d_hermite_rr_cert"), &E_hi);
        if (br_cmp(&best_lo, &E_hi) >= 0) die("2D YM E_lo >= E_hi");
        char b_lo[64], b_hi[64], b_w[64];
        br_to_dec12_mode(b_lo, sizeof(b_lo), &best_lo, -1);
        br_to_dec12_mode(b_hi, sizeof(b_hi), &E_hi, 1);
        br_sub(&width, &E_hi, &best_lo);
        br_to_dec12_mode(b_w, sizeof(b_w), &width, 1);
        if (strcmp(b_lo, j_str(j_req(entry, "best_E_lo_dec12"))) != 0) die("2D YM best_E_lo_dec12 mismatch");
        if (strcmp(b_hi, j_str(j_req(entry, "best_E_hi_dec12"))) != 0) die("2D YM best_E_hi_dec12 mismatch");
        if (strcmp(b_hi, j_str(j_req(j_req(entry, "unconditional_2d_hermite_rr_cert"), "E_hi_dec12"))) != 0) die("2D YM E_hi_dec12 mismatch");
        if (strcmp(b_w, j_str(j_req(entry, "bracket_width_dec12"))) != 0) die("2D YM bracket_width_dec12 mismatch");
        strcpy(lo_outs[s], b_lo);
        strcpy(hi_outs[s], b_hi);
        br_free(&best_lo); br_free(&cur_lo); br_free(&E_hi); br_free(&width);
    }
    json_free(root);
}

static size_t verify_2d_samples_file(const char *path) {
    JsonVal *root = json_load_file(path);
    const JsonVal *pma = j_req(root, "position_moment_audit");
    const JsonVal *samples = j_req(pma, "exact_verify_samples");
    if (samples->type != J_ARR || samples->len != 9) die("2D sample count mismatch");
    size_t checked = 0;
    for (size_t i = 0; i < samples->len; i++) {
        const JsonVal *s = samples->arr[i];
        size_t D = (size_t)j_i64(j_req(s, "D"));
        size_t n = (size_t)j_i64(j_req(s, "size"));
        BigRat h_scale, c_scale;
        br_init(&h_scale); br_init(&c_scale);
        br_parse_str(&h_scale, j_str(j_req(s, "herm_scale")));
        br_parse_str(&c_scale, j_str(j_req(s, "cheb_scale")));
        bool expected = j_bool(j_req(s, "exact_pd"));

        RatMat H = unpack_sym_upper(n, j_req(s, "H_upper"));
        bool ex_m = rm_exact_ldlt_pd(&H);
        RatMat C_he = build_2d_d4_position_congruence(D, "herm_dyadic", &h_scale);
        RatMat C_ch = build_2d_d4_position_congruence(D, "cheb", &c_scale);
        if (C_he.n != n || C_ch.n != n) die("2D congruence matrix dimension mismatch");
        RatMat M_he = rm_congruence(&C_he, &H);
        RatMat M_ch = rm_congruence(&C_ch, &H);
        bool ex_h = rm_exact_ldlt_pd(&M_he);
        bool ex_c = rm_exact_ldlt_pd(&M_ch);

        rm_free(&H); rm_free(&C_he); rm_free(&C_ch); rm_free(&M_he); rm_free(&M_ch);
        br_free(&h_scale); br_free(&c_scale);
        if (ex_m != expected || ex_h != expected || ex_c != expected) {
            die("2D position-moment congruence invariance mismatch");
        }
        checked++;
    }
    json_free(root);
    return checked;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr,
                "Usage:\n"
                "  %s --verify-all <results_dir>\n"
                "  %s --bench-c11 <results_dir>\n"
                "  %s --verify-1d-samples <json>\n"
                "  %s --verify-1d-bareiss <json>\n"
                "  %s --verify-1d-brackets <json>\n"
                "  %s --verify-2d-certs <json>\n"
                "  %s --verify-2d-samples <json>\n",
                argv[0], argv[0], argv[0], argv[0], argv[0], argv[0], argv[0]);
        return 2;
    }

    const char *mode = argv[1];
    const char *arg = argv[2];

    if (strcmp(mode, "--verify-all") == 0 || strcmp(mode, "--bench-c11") == 0) {
        bool bench = (strcmp(mode, "--bench-c11") == 0);
        char p1[1024], p2[1024], p3[1024], p4[1024], p5[1024];
        snprintf(p1, sizeof(p1), "%s/ortho_1d_cliff_audit.json", arg);
        snprintf(p2, sizeof(p2), "%s/bareiss_1d_benchmarks.json", arg);
        snprintf(p3, sizeof(p3), "%s/brackets_1d_certs.json", arg);
        snprintf(p4, sizeof(p4), "%s/ym_2d_certs.json", arg);
        snprintf(p5, sizeof(p5), "%s/ym_2d_fp64_audit.json", arg);

        size_t n1d = verify_1d_samples_file(p1);
        size_t nbits = verify_1d_bareiss_file(p2, bench);
        char q_lo[64], q_hi[64], dw_lo[64], dw_hi[64], dE_lo[64], dE_hi[64];
        verify_1d_brackets_file(p3, q_lo, q_hi, dw_lo, dw_hi, dE_lo, dE_hi);
        char m_lo[64], m_hi[64], p_lo[64], p_hi[64];
        verify_2d_certs_file(p4, m_lo, m_hi, p_lo, p_hi);
        size_t n2d = verify_2d_samples_file(p5);

        printf("YM_ORTHO_EXACT_VERIFY_OK (samples_1d=%zu, bareiss_rows=%zu, samples_2d=%zu, "
               "quartic_E0=[%s,%s], dw_E0=[%s,%s], dw_dE_hi=%s (heuristic_lo=%s), "
               "ym_massive=[%s,%s], ym_pure=[%s,%s])\n",
               n1d, nbits, n2d,
               q_lo, q_hi, dw_lo, dw_hi, dE_hi, dE_lo,
               m_lo, m_hi, p_lo, p_hi);
        return 0;
    }
    if (strcmp(mode, "--verify-1d-samples") == 0) {
        size_t n = verify_1d_samples_file(arg);
        printf("C11_1D_SAMPLES_OK (%zu)\n", n);
        return 0;
    }
    if (strcmp(mode, "--verify-1d-bareiss") == 0) {
        size_t n = verify_1d_bareiss_file(arg, false);
        printf("C11_1D_BAREISS_OK (%zu)\n", n);
        return 0;
    }
    if (strcmp(mode, "--verify-1d-brackets") == 0) {
        char q_lo[64], q_hi[64], dw_lo[64], dw_hi[64], dE_lo[64], dE_hi[64];
        verify_1d_brackets_file(arg, q_lo, q_hi, dw_lo, dw_hi, dE_lo, dE_hi);
        printf("C11_1D_BRACKETS_OK\n");
        return 0;
    }
    if (strcmp(mode, "--verify-2d-certs") == 0) {
        char m_lo[64], m_hi[64], p_lo[64], p_hi[64];
        verify_2d_certs_file(arg, m_lo, m_hi, p_lo, p_hi);
        printf("C11_2D_CERTS_OK\n");
        return 0;
    }
    if (strcmp(mode, "--verify-2d-samples") == 0) {
        size_t n = verify_2d_samples_file(arg);
        printf("C11_2D_SAMPLES_OK (%zu)\n", n);
        return 0;
    }
    fprintf(stderr, "Unknown mode: %s\n", mode);
    return 2;
}
