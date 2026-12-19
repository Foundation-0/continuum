/*
 * Standalone zero-float ISO C11 exact rational certificate verifier for:
 *   1. 2D pure coupled Yang-Mills H = p_x^2 + p_y^2 + x^2 y^2 unconditional
 *      mass gap (Weyl-algebra dual bounds + Bazley-Fox + Hermite Temple-Kato).
 *   2. 1D symmetric double-well H = p^2 + (x^2 - a^2)^2 instanton tunneling
 *      splittings for a in {1, 3/2, 2, 5/2, 3}.
 *   3. Graded Diagonal Congruence Bareiss vs Raw Bareiss speedup & bit-width
 *      benchmark (--bench-graded).
 *
 * Strictly zero floating-point types or operations, zero external libraries.
 */

#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void die(const char *msg) {
    fprintf(stderr, "ERROR: %s\n", msg);
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) die("Out of memory");
    return p;
}

static void *xcalloc(size_t nm, size_t sz) {
    void *p = calloc(nm ? nm : 1, sz ? sz : 1);
    if (!p) die("Out of memory");
    return p;
}

static void *xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n ? n : 1);
    if (!p) die("Out of memory");
    return p;
}

/* ============================================================================
 * Arbitrary-Precision Signed Integer (BigInt, base 2^32)
 * ============================================================================ */

typedef struct {
    uint32_t *d;
    size_t n;
    size_t cap;
    int sign; /* 0 for zero, +1 positive, -1 negative */
} BigInt;

static void bi_init(BigInt *a) {
    a->d = NULL;
    a->n = 0;
    a->cap = 0;
    a->sign = 0;
}

static void bi_clear(BigInt *a) {
    free(a->d);
    a->d = NULL;
    a->n = 0;
    a->cap = 0;
    a->sign = 0;
}

static void bi_reserve(BigInt *a, size_t cap) {
    if (cap > a->cap) {
        size_t nc = a->cap ? a->cap * 2 : 4;
        if (nc < cap) nc = cap;
        a->d = (uint32_t *)xrealloc(a->d, nc * sizeof(uint32_t));
        a->cap = nc;
    }
}

static void bi_trim(BigInt *a) {
    while (a->n > 0 && a->d[a->n - 1] == 0) a->n--;
    if (a->n == 0) a->sign = 0;
}

static bool bi_is_zero(const BigInt *a) { return a->sign == 0; }

static void bi_set_zero(BigInt *a) {
    a->n = 0;
    a->sign = 0;
}

static void bi_set_u64(BigInt *a, uint64_t v) {
    if (v == 0) {
        bi_set_zero(a);
        return;
    }
    bi_reserve(a, 2);
    a->d[0] = (uint32_t)(v & 0xFFFFFFFFu);
    uint32_t hi = (uint32_t)(v >> 32);
    if (hi) {
        a->d[1] = hi;
        a->n = 2;
    } else {
        a->n = 1;
    }
    a->sign = 1;
}

static void bi_set_i64(BigInt *a, int64_t v) {
    if (v == 0) {
        bi_set_zero(a);
        return;
    }
    uint64_t mag = (v < 0) ? (uint64_t)(-(v + 1)) + 1u : (uint64_t)v;
    bi_set_u64(a, mag);
    a->sign = (v < 0) ? -1 : 1;
}

static void bi_copy(BigInt *dst, const BigInt *src) {
    if (dst == src) return;
    if (src->sign == 0) {
        bi_set_zero(dst);
        return;
    }
    bi_reserve(dst, src->n);
    memcpy(dst->d, src->d, src->n * sizeof(uint32_t));
    dst->n = src->n;
    dst->sign = src->sign;
}

static void bi_swap(BigInt *a, BigInt *b) {
    BigInt t = *a;
    *a = *b;
    *b = t;
}

static void bi_neg(BigInt *a) {
    if (a->sign != 0) a->sign = -a->sign;
}

static void bi_abs(BigInt *dst, const BigInt *src) {
    bi_copy(dst, src);
    if (dst->sign < 0) dst->sign = 1;
}

static size_t bi_bitlen(const BigInt *a) {
    if (a->sign == 0) return 0;
    uint32_t top = a->d[a->n - 1];
    size_t bits = (a->n - 1) * 32;
    while (top) {
        bits++;
        top >>= 1;
    }
    return bits;
}

static size_t bi_ctz(const BigInt *a) {
    if (a->sign == 0) return 0;
    size_t i = 0;
    while (i < a->n && a->d[i] == 0) i++;
    uint32_t w = a->d[i];
    size_t z = i * 32;
    while ((w & 1u) == 0u) {
        z++;
        w >>= 1;
    }
    return z;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->n != b->n) return (a->n < b->n) ? -1 : 1;
    for (size_t i = a->n; i-- > 0;) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = bi_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

static bool bi_is_one(const BigInt *a) {
    return a->sign == 1 && a->n == 1 && a->d[0] == 1u;
}

static void bi_add_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    size_t n = (a->n > b->n) ? a->n : b->n;
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, n + 1);
    uint64_t carry = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t av = (i < a->n) ? a->d[i] : 0u;
        uint64_t bv = (i < b->n) ? b->d[i] : 0u;
        uint64_t s = av + bv + carry;
        res.d[i] = (uint32_t)(s & 0xFFFFFFFFu);
        carry = s >> 32;
    }
    if (carry) {
        res.d[n] = (uint32_t)carry;
        res.n = n + 1;
    } else {
        res.n = n;
    }
    res.sign = (res.n > 0) ? 1 : 0;
    bi_trim(&res);
    bi_clear(out);
    *out = res;
}

/* Assumes |a| >= |b| */
static void bi_sub_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, a->n);
    int64_t borrow = 0;
    for (size_t i = 0; i < a->n; i++) {
        int64_t av = (int64_t)a->d[i];
        int64_t bv = (i < b->n) ? (int64_t)b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += ((int64_t)1 << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        res.d[i] = (uint32_t)diff;
    }
    res.n = a->n;
    res.sign = 1;
    bi_trim(&res);
    bi_clear(out);
    *out = res;
}

static void bi_add(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) { bi_copy(out, b); return; }
    if (b->sign == 0) { bi_copy(out, a); return; }
    if (a->sign == b->sign) {
        int s = a->sign;
        bi_add_abs(out, a, b);
        if (out->sign != 0) out->sign = s;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_set_zero(out);
        } else if (c > 0) {
            int s = a->sign;
            bi_sub_abs(out, a, b);
            if (out->sign != 0) out->sign = s;
        } else {
            int s = b->sign;
            bi_sub_abs(out, b, a);
            if (out->sign != 0) out->sign = s;
        }
    }
}

static void bi_sub(BigInt *out, const BigInt *a, const BigInt *b) {
    if (b->sign == 0) { bi_copy(out, a); return; }
    BigInt nb;
    bi_init(&nb);
    bi_copy(&nb, b);
    nb.sign = -nb.sign;
    bi_add(out, a, &nb);
    bi_clear(&nb);
}

static void bi_mul_u32(BigInt *out, const BigInt *a, uint32_t m) {
    if (a->sign == 0 || m == 0) {
        bi_set_zero(out);
        return;
    }
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, a->n + 1);
    uint64_t carry = 0;
    for (size_t i = 0; i < a->n; i++) {
        uint64_t p = (uint64_t)a->d[i] * (uint64_t)m + carry;
        res.d[i] = (uint32_t)(p & 0xFFFFFFFFu);
        carry = p >> 32;
    }
    if (carry) {
        res.d[a->n] = (uint32_t)carry;
        res.n = a->n + 1;
    } else {
        res.n = a->n;
    }
    res.sign = a->sign;
    bi_trim(&res);
    bi_clear(out);
    *out = res;
}

static void bi_mul(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_set_zero(out);
        return;
    }
    size_t rn = a->n + b->n;
    BigInt res;
    bi_init(&res);
    res.d = (uint32_t *)xcalloc(rn, sizeof(uint32_t));
    res.cap = rn;
    res.n = rn;
    for (size_t i = 0; i < a->n; i++) {
        uint64_t carry = 0;
        uint64_t ai = a->d[i];
        for (size_t j = 0; j < b->n; j++) {
            uint64_t cur = (uint64_t)res.d[i + j] + ai * (uint64_t)b->d[j] + carry;
            res.d[i + j] = (uint32_t)(cur & 0xFFFFFFFFu);
            carry = cur >> 32;
        }
        res.d[i + b->n] = (uint32_t)((uint64_t)res.d[i + b->n] + carry);
    }
    res.sign = a->sign * b->sign;
    bi_trim(&res);
    bi_clear(out);
    *out = res;
}

static void bi_shl(BigInt *out, const BigInt *a, size_t bits) {
    if (a->sign == 0 || bits == 0) {
        bi_copy(out, a);
        return;
    }
    size_t word_sh = bits / 32;
    size_t bit_sh = bits % 32;
    size_t rn = a->n + word_sh + (bit_sh ? 1 : 0);
    BigInt res;
    bi_init(&res);
    res.d = (uint32_t *)xcalloc(rn, sizeof(uint32_t));
    res.cap = rn;
    res.n = rn;
    if (bit_sh == 0) {
        memcpy(res.d + word_sh, a->d, a->n * sizeof(uint32_t));
    } else {
        uint32_t carry = 0;
        for (size_t i = 0; i < a->n; i++) {
            uint32_t w = a->d[i];
            res.d[i + word_sh] = (w << bit_sh) | carry;
            carry = w >> (32 - bit_sh);
        }
        res.d[a->n + word_sh] = carry;
    }
    res.sign = a->sign;
    bi_trim(&res);
    bi_clear(out);
    *out = res;
}

static void bi_shr_abs(BigInt *out, const BigInt *a, size_t bits) {
    if (a->sign == 0) {
        bi_set_zero(out);
        return;
    }
    if (bits == 0) {
        bi_abs(out, a);
        return;
    }
    size_t word_sh = bits / 32;
    size_t bit_sh = bits % 32;
    if (word_sh >= a->n) {
        bi_set_zero(out);
        return;
    }
    size_t rn = a->n - word_sh;
    BigInt res;
    bi_init(&res);
    bi_reserve(&res, rn);
    if (bit_sh == 0) {
        memcpy(res.d, a->d + word_sh, rn * sizeof(uint32_t));
    } else {
        for (size_t i = 0; i < rn; i++) {
            uint32_t lo = a->d[i + word_sh] >> bit_sh;
            uint32_t hi = (i + word_sh + 1 < a->n) ? (a->d[i + word_sh + 1] << (32 - bit_sh)) : 0u;
            res.d[i] = lo | hi;
        }
    }
    res.n = rn;
    res.sign = 1;
    bi_trim(&res);
    bi_clear(out);
    *out = res;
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
        bi_reserve(&q, a->n);
        q.n = a->n;
    }
    uint64_t rem = 0;
    for (size_t i = a->n; i-- > 0;) {
        uint64_t cur = (rem << 32) | (uint64_t)a->d[i];
        uint32_t qd = (uint32_t)(cur / d);
        rem = cur % d;
        if (q_out) q.d[i] = qd;
    }
    if (q_out) {
        q.sign = a->sign;
        bi_trim(&q);
        bi_clear(q_out);
        *q_out = q;
    }
    return (uint32_t)rem;
}

/* Unsigned Knuth Algorithm D: |u| = q * |v| + r, 0 <= r < |v| */
static void bi_divmod_abs(BigInt *q_out, BigInt *r_out, const BigInt *u, const BigInt *v) {
    if (v->sign == 0) die("Division by zero");
    int cmp = bi_cmp_abs(u, v);
    if (cmp < 0) {
        if (r_out) bi_abs(r_out, u);
        if (q_out) bi_set_zero(q_out);
        return;
    }
    if (cmp == 0) {
        if (q_out) bi_set_u64(q_out, 1);
        if (r_out) bi_set_zero(r_out);
        return;
    }
    if (v->n == 1) {
        BigInt q;
        bi_init(&q);
        uint32_t rem = bi_divmod_u32(&q, u, v->d[0]);
        if (q.sign < 0) q.sign = 1;
        if (q_out) { bi_clear(q_out); *q_out = q; } else bi_clear(&q);
        if (r_out) bi_set_u64(r_out, rem);
        return;
    }

    size_t n = v->n;
    size_t m = u->n - n;

    uint32_t top = v->d[n - 1];
    unsigned sh = 0;
    while ((top & 0x80000000u) == 0u) { top <<= 1; sh++; }

    uint32_t *vn = (uint32_t *)xmalloc(n * sizeof(uint32_t));
    uint32_t *un = (uint32_t *)xcalloc(u->n + 1, sizeof(uint32_t));
    if (sh == 0) {
        memcpy(vn, v->d, n * sizeof(uint32_t));
        memcpy(un, u->d, u->n * sizeof(uint32_t));
        un[u->n] = 0;
    } else {
        for (size_t i = n; i-- > 1;) {
            vn[i] = (v->d[i] << sh) | (v->d[i - 1] >> (32 - sh));
        }
        vn[0] = v->d[0] << sh;
        un[u->n] = u->d[u->n - 1] >> (32 - sh);
        for (size_t i = u->n - 1; i > 0; i--) {
            un[i] = (u->d[i] << sh) | (u->d[i - 1] >> (32 - sh));
        }
        un[0] = u->d[0] << sh;
    }

    uint32_t *qd = (uint32_t *)xcalloc(m + 1, sizeof(uint32_t));
    const uint64_t BASE = (uint64_t)1 << 32;

    for (size_t j = m + 1; j-- > 0;) {
        uint64_t num = ((uint64_t)un[j + n] << 32) | (uint64_t)un[j + n - 1];
        uint64_t qhat = num / (uint64_t)vn[n - 1];
        uint64_t rhat = num % (uint64_t)vn[n - 1];
        while (qhat >= BASE || qhat * (uint64_t)vn[n - 2] > BASE * rhat + (uint64_t)un[j + n - 2]) {
            qhat--;
            rhat += (uint64_t)vn[n - 1];
            if (rhat >= BASE) break;
        }
        int64_t borrow = 0;
        for (size_t i = 0; i < n; i++) {
            uint64_t p = qhat * (uint64_t)vn[i];
            int64_t t = (int64_t)un[j + i] - borrow - (int64_t)(p & 0xFFFFFFFFu);
            un[j + i] = (uint32_t)t;
            borrow = (int64_t)(p >> 32) - (t >> 32);
        }
        int64_t t_top = (int64_t)un[j + n] - borrow;
        un[j + n] = (uint32_t)t_top;
        qd[j] = (uint32_t)qhat;
        if (t_top < 0) {
            qd[j]--;
            uint64_t carry = 0;
            for (size_t i = 0; i < n; i++) {
                uint64_t s = (uint64_t)un[j + i] + (uint64_t)vn[i] + carry;
                un[j + i] = (uint32_t)(s & 0xFFFFFFFFu);
                carry = s >> 32;
            }
            un[j + n] = (uint32_t)((uint64_t)un[j + n] + carry);
        }
    }

    if (q_out) {
        BigInt q;
        bi_init(&q);
        q.d = qd;
        q.n = m + 1;
        q.cap = m + 1;
        q.sign = 1;
        bi_trim(&q);
        bi_clear(q_out);
        *q_out = q;
    } else {
        free(qd);
    }

    if (r_out) {
        BigInt r;
        bi_init(&r);
        bi_reserve(&r, n);
        if (sh == 0) {
            memcpy(r.d, un, n * sizeof(uint32_t));
        } else {
            for (size_t i = 0; i + 1 < n; i++) {
                r.d[i] = (un[i] >> sh) | (un[i + 1] << (32 - sh));
            }
            r.d[n - 1] = un[n - 1] >> sh;
        }
        r.n = n;
        r.sign = 1;
        bi_trim(&r);
        bi_clear(r_out);
        *r_out = r;
    }

    free(vn);
    free(un);
}

/* Truncating signed divmod: a = q * b + r, sign(r) == sign(a) or 0 */
static void bi_divmod_trunc(BigInt *q_out, BigInt *r_out, const BigInt *a, const BigInt *b) {
    if (b->sign == 0) die("Signed division by zero");
    int sa = a->sign, sb = b->sign;
    BigInt q, r;
    bi_init(&q);
    bi_init(&r);
    bi_divmod_abs(&q, &r, a, b);
    if (q.sign != 0) q.sign = sa * sb;
    if (r.sign != 0) r.sign = sa;
    if (q_out) { bi_clear(q_out); *q_out = q; } else bi_clear(&q);
    if (r_out) { bi_clear(r_out); *r_out = r; } else bi_clear(&r);
}

/* Exact division: fails if remainder != 0 */
static void bi_divexact(BigInt *q_out, const BigInt *a, const BigInt *b) {
    BigInt r;
    bi_init(&r);
    bi_divmod_trunc(q_out, &r, a, b);
    if (!bi_is_zero(&r)) die("Exact divisibility invariant violated");
    bi_clear(&r);
}

/* Floor division (b > 0): returns floor(a / b) */
static void bi_floordiv_pos(BigInt *q_out, const BigInt *a, const BigInt *b) {
    if (b->sign <= 0) die("bi_floordiv_pos requires b > 0");
    BigInt q, r;
    bi_init(&q);
    bi_init(&r);
    bi_divmod_trunc(&q, &r, a, b);
    if (r.sign < 0) {
        BigInt one;
        bi_init(&one);
        bi_set_i64(&one, 1);
        bi_sub(&q, &q, &one);
        bi_clear(&one);
    }
    bi_clear(&r);
    bi_clear(q_out);
    *q_out = q;
}

/* Ceil division (b > 0): returns ceil(a / b) */
static void bi_ceildiv_pos(BigInt *q_out, const BigInt *a, const BigInt *b) {
    if (b->sign <= 0) die("bi_ceildiv_pos requires b > 0");
    BigInt q, r;
    bi_init(&q);
    bi_init(&r);
    bi_divmod_trunc(&q, &r, a, b);
    if (r.sign > 0) {
        BigInt one;
        bi_init(&one);
        bi_set_i64(&one, 1);
        bi_add(&q, &q, &one);
        bi_clear(&one);
    }
    bi_clear(&r);
    bi_clear(q_out);
    *q_out = q;
}

static uint64_t u64_gcd(uint64_t a, uint64_t b) {
    while (b) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static void bi_gcd(BigInt *out, const BigInt *a_in, const BigInt *b_in) {
    if (a_in->sign == 0) { bi_abs(out, b_in); return; }
    if (b_in->sign == 0) { bi_abs(out, a_in); return; }
    if (a_in->n <= 2 && b_in->n <= 2) {
        uint64_t x = (uint64_t)a_in->d[0] | (a_in->n == 2 ? ((uint64_t)a_in->d[1] << 32) : 0u);
        uint64_t y = (uint64_t)b_in->d[0] | (b_in->n == 2 ? ((uint64_t)b_in->d[1] << 32) : 0u);
        bi_set_u64(out, u64_gcd(x, y));
        return;
    }
    BigInt a, b, r;
    bi_init(&a); bi_init(&b); bi_init(&r);
    bi_abs(&a, a_in);
    bi_abs(&b, b_in);
    while (!bi_is_zero(&b)) {
        if (a.n <= 2 && b.n <= 2) {
            uint64_t x = (uint64_t)a.d[0] | (a.n == 2 ? ((uint64_t)a.d[1] << 32) : 0u);
            uint64_t y = (uint64_t)b.d[0] | (b.n == 2 ? ((uint64_t)b.d[1] << 32) : 0u);
            bi_set_u64(&a, u64_gcd(x, y));
            break;
        }
        bi_divmod_abs(NULL, &r, &a, &b);
        bi_swap(&a, &b);
        bi_swap(&b, &r);
    }
    bi_clear(&b);
    bi_clear(&r);
    bi_clear(out);
    *out = a;
}

static void bi_lcm(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) { bi_set_zero(out); return; }
    BigInt g, q;
    bi_init(&g); bi_init(&q);
    bi_gcd(&g, a, b);
    bi_divexact(&q, a, &g);
    bi_mul(out, &q, b);
    if (out->sign < 0) out->sign = 1;
    bi_clear(&g);
    bi_clear(&q);
}

static void bi_isqrt(BigInt *out, const BigInt *n) {
    if (n->sign < 0) die("isqrt of negative integer");
    if (n->sign == 0) { bi_set_zero(out); return; }
    size_t bl = bi_bitlen(n);
    BigInt x, y, q, s;
    bi_init(&x); bi_init(&y); bi_init(&q); bi_init(&s);
    bi_set_u64(&x, 1);
    bi_shl(&x, &x, (bl + 1) / 2);
    for (;;) {
        bi_divmod_abs(&q, NULL, n, &x);
        bi_add(&s, &x, &q);
        bi_shr_abs(&y, &s, 1);
        if (bi_cmp(&y, &x) >= 0) break;
        bi_copy(&x, &y);
    }
    bi_clear(&y); bi_clear(&q); bi_clear(&s);
    bi_clear(out);
    *out = x;
}

static void bi_parse_slice(BigInt *out, const char *s, size_t len) {
    if (len == 0) die("Empty integer string");
    int sign = 1;
    size_t i = 0;
    if (s[i] == '-') { sign = -1; i++; }
    else if (s[i] == '+') { i++; }
    if (i >= len) die("Invalid integer string");
    bi_set_zero(out);
    uint32_t chunk = 0;
    uint32_t mult = 1;
    for (; i < len; i++) {
        char c = s[i];
        if (c < '0' || c > '9') die("Non-digit in integer string");
        chunk = chunk * 10u + (uint32_t)(c - '0');
        mult *= 10u;
        if (mult == 1000000000u) {
            bi_mul_u32(out, out, mult);
            BigInt addv;
            bi_init(&addv);
            bi_set_u64(&addv, chunk);
            bi_add(out, out, &addv);
            bi_clear(&addv);
            chunk = 0;
            mult = 1;
        }
    }
    if (mult > 1) {
        bi_mul_u32(out, out, mult);
        BigInt addv;
        bi_init(&addv);
        bi_set_u64(&addv, chunk);
        bi_add(out, out, &addv);
        bi_clear(&addv);
    }
    if (out->sign != 0) out->sign = sign;
}

static char *bi_to_str(const BigInt *a) {
    if (a->sign == 0) {
        char *z = (char *)xmalloc(2);
        z[0] = '0'; z[1] = '\0';
        return z;
    }
    BigInt cur;
    bi_init(&cur);
    bi_abs(&cur, a);
    size_t cap = cur.n * 2 + 4;
    uint32_t *chunks = (uint32_t *)xmalloc(cap * sizeof(uint32_t));
    size_t cnt = 0;
    while (!bi_is_zero(&cur)) {
        if (cnt >= cap) {
            cap *= 2;
            chunks = (uint32_t *)xrealloc(chunks, cap * sizeof(uint32_t));
        }
        chunks[cnt++] = bi_divmod_u32(&cur, &cur, 1000000000u);
    }
    bi_clear(&cur);
    size_t bufsz = cnt * 9 + 4;
    char *buf = (char *)xmalloc(bufsz);
    char *p = buf;
    if (a->sign < 0) *p++ = '-';
    {
        uint32_t v = chunks[cnt - 1];
        char tmp[16];
        size_t k = 0;
        do {
            tmp[k++] = (char)('0' + (v % 10u));
            v /= 10u;
        } while (v > 0);
        while (k > 0) *p++ = tmp[--k];
    }
    for (size_t i = cnt - 1; i-- > 0;) {
        uint32_t v = chunks[i];
        for (int d = 8; d >= 0; d--) {
            p[d] = (char)('0' + (v % 10u));
            v /= 10u;
        }
        p += 9;
    }
    *p = '\0';
    free(chunks);
    return buf;
}

/* ============================================================================
 * Arbitrary-Precision Exact Rational (BigRat)
 * ============================================================================ */

typedef struct {
    BigInt num;
    BigInt den;
} BigRat;

static void br_init(BigRat *r) {
    bi_init(&r->num);
    bi_init(&r->den);
    bi_set_u64(&r->den, 1);
}

static void br_clear(BigRat *r) {
    bi_clear(&r->num);
    bi_clear(&r->den);
}

static void br_normalize(BigRat *r) {
    if (r->den.sign == 0) die("Rational zero denominator");
    if (r->num.sign == 0) {
        bi_set_u64(&r->den, 1);
        return;
    }
    if (r->den.sign < 0) {
        bi_neg(&r->num);
        bi_neg(&r->den);
    }
    if (!bi_is_one(&r->den)) {
        BigInt g;
        bi_init(&g);
        bi_gcd(&g, &r->num, &r->den);
        if (!bi_is_one(&g)) {
            bi_divexact(&r->num, &r->num, &g);
            bi_divexact(&r->den, &r->den, &g);
        }
        bi_clear(&g);
    }
}

static void br_set_zero(BigRat *r) {
    bi_set_zero(&r->num);
    bi_set_u64(&r->den, 1);
}

static void br_set_i64(BigRat *r, int64_t p, int64_t q) {
    if (q == 0) die("Zero denominator in br_set_i64");
    bi_set_i64(&r->num, p);
    bi_set_i64(&r->den, q);
    br_normalize(r);
}

static void br_copy(BigRat *dst, const BigRat *src) {
    if (dst == src) return;
    bi_copy(&dst->num, &src->num);
    bi_copy(&dst->den, &src->den);
}

static bool br_is_zero(const BigRat *r) { return bi_is_zero(&r->num); }

static void br_neg(BigRat *r) { bi_neg(&r->num); }

static void br_abs(BigRat *dst, const BigRat *src) {
    br_copy(dst, src);
    if (dst->num.sign < 0) dst->num.sign = 1;
}

static void br_parse(BigRat *out, const char *s) {
    if (!s || !*s) die("Empty rational string");
    const char *sl = strchr(s, '/');
    if (!sl) {
        bi_parse_slice(&out->num, s, strlen(s));
        bi_set_u64(&out->den, 1);
    } else {
        if (strchr(sl + 1, '/')) die("Multiple slashes in rational string");
        bi_parse_slice(&out->num, s, (size_t)(sl - s));
        bi_parse_slice(&out->den, sl + 1, strlen(sl + 1));
        if (out->den.sign <= 0) die("Non-positive denominator in rational string");
        br_normalize(out);
    }
}

static int br_cmp(const BigRat *a, const BigRat *b) {
    if (a->num.sign != b->num.sign) return (a->num.sign < b->num.sign) ? -1 : 1;
    if (a->num.sign == 0) return 0;
    BigInt lhs, rhs;
    bi_init(&lhs); bi_init(&rhs);
    bi_mul(&lhs, &a->num, &b->den);
    bi_mul(&rhs, &b->num, &a->den);
    int c = bi_cmp(&lhs, &rhs);
    bi_clear(&lhs); bi_clear(&rhs);
    return c;
}

static bool br_eq(const BigRat *a, const BigRat *b) {
    return bi_cmp(&a->num, &b->num) == 0 && bi_cmp(&a->den, &b->den) == 0;
}

static void br_add(BigRat *out, const BigRat *a, const BigRat *b) {
    if (br_is_zero(a)) { br_copy(out, b); return; }
    if (br_is_zero(b)) { br_copy(out, a); return; }
    BigInt g, da, db, t1, t2, num, den;
    bi_init(&g); bi_init(&da); bi_init(&db);
    bi_init(&t1); bi_init(&t2); bi_init(&num); bi_init(&den);
    bi_gcd(&g, &a->den, &b->den);
    if (bi_is_one(&g)) {
        bi_mul(&t1, &a->num, &b->den);
        bi_mul(&t2, &b->num, &a->den);
        bi_add(&num, &t1, &t2);
        bi_mul(&den, &a->den, &b->den);
    } else {
        bi_divexact(&da, &a->den, &g);
        bi_divexact(&db, &b->den, &g);
        bi_mul(&t1, &a->num, &db);
        bi_mul(&t2, &b->num, &da);
        bi_add(&num, &t1, &t2);
        bi_mul(&den, &da, &b->den);
    }
    bi_clear(&out->num); bi_clear(&out->den);
    out->num = num;
    out->den = den;
    br_normalize(out);
    bi_clear(&g); bi_clear(&da); bi_clear(&db);
    bi_clear(&t1); bi_clear(&t2);
}

static void br_sub(BigRat *out, const BigRat *a, const BigRat *b) {
    if (br_is_zero(b)) { br_copy(out, a); return; }
    BigRat nb;
    br_init(&nb);
    br_copy(&nb, b);
    br_neg(&nb);
    br_add(out, a, &nb);
    br_clear(&nb);
}

static void br_mul(BigRat *out, const BigRat *a, const BigRat *b) {
    if (br_is_zero(a) || br_is_zero(b)) { br_set_zero(out); return; }
    BigInt g1, g2, na, nb, da, db, num, den;
    bi_init(&g1); bi_init(&g2);
    bi_init(&na); bi_init(&nb); bi_init(&da); bi_init(&db);
    bi_init(&num); bi_init(&den);
    bi_gcd(&g1, &a->num, &b->den);
    bi_gcd(&g2, &b->num, &a->den);
    bi_divexact(&na, &a->num, &g1);
    bi_divexact(&db, &b->den, &g1);
    bi_divexact(&nb, &b->num, &g2);
    bi_divexact(&da, &a->den, &g2);
    bi_mul(&num, &na, &nb);
    bi_mul(&den, &da, &db);
    bi_clear(&out->num); bi_clear(&out->den);
    out->num = num;
    out->den = den;
    if (out->den.sign < 0) { bi_neg(&out->num); bi_neg(&out->den); }
    bi_clear(&g1); bi_clear(&g2);
    bi_clear(&na); bi_clear(&nb); bi_clear(&da); bi_clear(&db);
}

static void br_div(BigRat *out, const BigRat *a, const BigRat *b) {
    if (br_is_zero(b)) die("Rational division by zero");
    BigRat inv;
    br_init(&inv);
    bi_copy(&inv.num, &b->den);
    bi_copy(&inv.den, &b->num);
    if (inv.den.sign < 0) { bi_neg(&inv.num); bi_neg(&inv.den); }
    br_mul(out, a, &inv);
    br_clear(&inv);
}

static void br_mul_i64(BigRat *out, const BigRat *a, int64_t k) {
    BigRat rk;
    br_init(&rk);
    br_set_i64(&rk, k, 1);
    br_mul(out, a, &rk);
    br_clear(&rk);
}

static void br_set_dyadic(BigRat *out, const BigInt *man, int shift) {
    bi_copy(&out->num, man);
    if (shift >= 0) {
        bi_set_u64(&out->den, 1);
        bi_shl(&out->den, &out->den, (size_t)shift);
    } else {
        bi_shl(&out->num, &out->num, (size_t)(-shift));
        bi_set_u64(&out->den, 1);
    }
    br_normalize(out);
}

static void br_floor_dyadic(BigRat *out, const BigRat *q, size_t shift) {
    BigInt num, r;
    bi_init(&num); bi_init(&r);
    bi_shl(&num, &q->num, shift);
    bi_floordiv_pos(&r, &num, &q->den);
    br_set_dyadic(out, &r, (int)shift);
    bi_clear(&num); bi_clear(&r);
}

static void br_ceil_dyadic(BigRat *out, const BigRat *q, size_t shift) {
    BigInt num, r;
    bi_init(&num); bi_init(&r);
    bi_shl(&num, &q->num, shift);
    bi_ceildiv_pos(&r, &num, &q->den);
    br_set_dyadic(out, &r, (int)shift);
    bi_clear(&num); bi_clear(&r);
}

static void br_nearest_dyadic(BigRat *out, const BigRat *q, size_t shift) {
    BigInt num, two_num, num_p, two_den, r;
    bi_init(&num); bi_init(&two_num); bi_init(&num_p); bi_init(&two_den); bi_init(&r);
    bi_shl(&num, &q->num, shift);
    int neg = (num.sign < 0);
    if (neg) bi_neg(&num);
    bi_shl(&two_num, &num, 1);
    bi_add(&num_p, &two_num, &q->den);
    bi_shl(&two_den, &q->den, 1);
    bi_divmod_abs(&r, NULL, &num_p, &two_den);
    if (neg) bi_neg(&r);
    br_set_dyadic(out, &r, (int)shift);
    bi_clear(&num); bi_clear(&two_num); bi_clear(&num_p); bi_clear(&two_den); bi_clear(&r);
}

static char *br_to_frac_str(const BigRat *r) {
    char *ns = bi_to_str(&r->num);
    if (bi_is_one(&r->den)) return ns;
    char *ds = bi_to_str(&r->den);
    size_t nlen = strlen(ns);
    size_t dlen = strlen(ds);
    char *out = (char *)xmalloc(nlen + dlen + 2);
    memcpy(out, ns, nlen);
    out[nlen] = '/';
    memcpy(out + nlen + 1, ds, dlen + 1);
    free(ns);
    free(ds);
    return out;
}

static char *br_to_dec10(const BigRat *q, bool round_up) {
    BigInt scale, p, scaled, ip, fp;
    bi_init(&scale); bi_init(&p); bi_init(&scaled); bi_init(&ip); bi_init(&fp);
    bi_set_u64(&scale, 10000000000ULL);
    bi_mul(&p, &q->num, &scale);
    if (round_up) bi_ceildiv_pos(&scaled, &p, &q->den);
    else bi_floordiv_pos(&scaled, &p, &q->den);
    bool neg = (scaled.sign < 0);
    if (neg) bi_neg(&scaled);
    bi_divmod_abs(&ip, &fp, &scaled, &scale);
    char *ips = bi_to_str(&ip);
    uint64_t fpv = 0;
    if (fp.n >= 1) fpv |= (uint64_t)fp.d[0];
    if (fp.n >= 2) fpv |= ((uint64_t)fp.d[1] << 32);
    size_t out_sz = strlen(ips) + 32;
    char *out = (char *)xmalloc(out_sz);
    int w = snprintf(out, out_sz, "%s%s.%010llu", neg ? "-" : "", ips, (unsigned long long)fpv);
    if (w < 0 || (size_t)w >= out_sz) die("br_to_dec10 formatting overflow");
    free(ips);
    bi_clear(&scale); bi_clear(&p); bi_clear(&scaled); bi_clear(&ip); bi_clear(&fp);
    return out;
}

static char *br_to_sci12(const BigRat *q, bool round_up) {
    if (q->num.sign <= 0) die("br_to_sci12 requires positive rational");
    BigInt p, d, ten_d, scale, num, val, ten_scale, lead, frac;
    bi_init(&p); bi_init(&d); bi_init(&ten_d);
    bi_init(&scale); bi_init(&num); bi_init(&val); bi_init(&ten_scale);
    bi_init(&lead); bi_init(&frac);
    bi_copy(&p, &q->num);
    bi_copy(&d, &q->den);
    int exp = 0;
    for (;;) {
        bi_mul_u32(&ten_d, &d, 10u);
        if (bi_cmp(&p, &ten_d) < 0) break;
        bi_copy(&d, &ten_d);
        exp++;
    }
    while (bi_cmp(&p, &d) < 0) {
        bi_mul_u32(&p, &p, 10u);
        exp--;
    }
    bi_set_u64(&scale, 1000000000000ULL);
    bi_mul(&num, &p, &scale);
    if (round_up) bi_ceildiv_pos(&val, &num, &d);
    else bi_floordiv_pos(&val, &num, &d);
    bi_mul_u32(&ten_scale, &scale, 10u);
    if (bi_cmp(&val, &ten_scale) >= 0) {
        bi_divmod_u32(&val, &val, 10u);
        exp++;
    }
    bi_divmod_abs(&lead, &frac, &val, &scale);
    uint64_t lv = (lead.n >= 1) ? lead.d[0] : 0;
    uint64_t fv = 0;
    if (frac.n >= 1) fv |= (uint64_t)frac.d[0];
    if (frac.n >= 2) fv |= ((uint64_t)frac.d[1] << 32);
    size_t out_sz = 64;
    char *out = (char *)xmalloc(out_sz);
    long long abs_exp = (exp >= 0) ? (long long)exp : -(long long)exp;
    int w = snprintf(out, out_sz, "%llu.%012llue%c%02lld",
                     (unsigned long long)lv, (unsigned long long)fv,
                     (exp >= 0) ? '+' : '-', abs_exp);
    if (w < 0 || (size_t)w >= out_sz) die("br_to_sci12 formatting overflow");
    bi_clear(&p); bi_clear(&d); bi_clear(&ten_d);
    bi_clear(&scale); bi_clear(&num); bi_clear(&val); bi_clear(&ten_scale);
    bi_clear(&lead); bi_clear(&frac);
    return out;
}

/* ============================================================================
 * Minimal Recursive-Descent JSON Parser
 * ============================================================================ */

typedef enum { J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ } JsonType;

typedef struct JsonVal JsonVal;
typedef struct {
    char *key;
    JsonVal *val;
} JsonKV;

struct JsonVal {
    JsonType type;
    bool bval;
    char *sval;
    JsonVal **items;
    size_t len;
    JsonKV *kvs;
};

static void json_free(JsonVal *v) {
    if (!v) return;
    free(v->sval);
    if (v->type == J_ARR) {
        for (size_t i = 0; i < v->len; i++) json_free(v->items[i]);
        free(v->items);
    } else if (v->type == J_OBJ) {
        for (size_t i = 0; i < v->len; i++) {
            free(v->kvs[i].key);
            json_free(v->kvs[i].val);
        }
        free(v->kvs);
    }
    free(v);
}

typedef struct {
    const char *p;
} JParser;

static void j_skip(JParser *jp) {
    while (*jp->p && (*jp->p == ' ' || *jp->p == '\t' || *jp->p == '\r' || *jp->p == '\n')) jp->p++;
}

static char *j_parse_raw_str(JParser *jp) {
    if (*jp->p != '"') die("JSON expected '\"'");
    jp->p++;
    size_t cap = 32, len = 0;
    char *buf = (char *)xmalloc(cap);
    while (*jp->p && *jp->p != '"') {
        char c = *jp->p++;
        if (c == '\\') {
            char e = *jp->p++;
            switch (e) {
                case '"': c = '"'; break;
                case '\\': c = '\\'; break;
                case '/': c = '/'; break;
                case 'b': c = '\b'; break;
                case 'f': c = '\f'; break;
                case 'n': c = '\n'; break;
                case 'r': c = '\r'; break;
                case 't': c = '\t'; break;
                default: die("Unsupported JSON escape");
            }
        }
        if (len + 2 > cap) {
            cap *= 2;
            buf = (char *)xrealloc(buf, cap);
        }
        buf[len++] = c;
    }
    if (*jp->p != '"') die("Unterminated JSON string");
    jp->p++;
    buf[len] = '\0';
    return buf;
}

static JsonVal *j_parse_val(JParser *jp);

static JsonVal *j_parse_val(JParser *jp) {
    j_skip(jp);
    JsonVal *v = (JsonVal *)xcalloc(1, sizeof(JsonVal));
    char c = *jp->p;
    if (c == '"') {
        v->type = J_STR;
        v->sval = j_parse_raw_str(jp);
        return v;
    }
    if (c == '[') {
        v->type = J_ARR;
        jp->p++;
        j_skip(jp);
        size_t cap = 0;
        if (*jp->p != ']') {
            for (;;) {
                JsonVal *el = j_parse_val(jp);
                if (v->len == cap) {
                    cap = cap ? cap * 2 : 8;
                    v->items = (JsonVal **)xrealloc(v->items, cap * sizeof(JsonVal *));
                }
                v->items[v->len++] = el;
                j_skip(jp);
                if (*jp->p == ',') { jp->p++; continue; }
                if (*jp->p == ']') break;
                die("JSON expected ',' or ']'");
            }
        }
        jp->p++;
        return v;
    }
    if (c == '{') {
        v->type = J_OBJ;
        jp->p++;
        j_skip(jp);
        size_t cap = 0;
        if (*jp->p != '}') {
            for (;;) {
                j_skip(jp);
                char *k = j_parse_raw_str(jp);
                j_skip(jp);
                if (*jp->p != ':') die("JSON expected ':'");
                jp->p++;
                JsonVal *val = j_parse_val(jp);
                if (v->len == cap) {
                    cap = cap ? cap * 2 : 8;
                    v->kvs = (JsonKV *)xrealloc(v->kvs, cap * sizeof(JsonKV));
                }
                v->kvs[v->len].key = k;
                v->kvs[v->len].val = val;
                v->len++;
                j_skip(jp);
                if (*jp->p == ',') { jp->p++; continue; }
                if (*jp->p == '}') break;
                die("JSON expected ',' or '}'");
            }
        }
        jp->p++;
        return v;
    }
    if (strncmp(jp->p, "true", 4) == 0) {
        v->type = J_BOOL; v->bval = true; jp->p += 4; return v;
    }
    if (strncmp(jp->p, "false", 5) == 0) {
        v->type = J_BOOL; v->bval = false; jp->p += 5; return v;
    }
    if (strncmp(jp->p, "null", 4) == 0) {
        v->type = J_NULL; jp->p += 4; return v;
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
        const char *st = jp->p;
        if (*jp->p == '-') jp->p++;
        while (*jp->p >= '0' && *jp->p <= '9') jp->p++;
        if (*jp->p == '.') {
            jp->p++;
            while (*jp->p >= '0' && *jp->p <= '9') jp->p++;
        }
        if (*jp->p == 'e' || *jp->p == 'E') {
            jp->p++;
            if (*jp->p == '+' || *jp->p == '-') jp->p++;
            while (*jp->p >= '0' && *jp->p <= '9') jp->p++;
        }
        size_t n = (size_t)(jp->p - st);
        v->type = J_NUM;
        v->sval = (char *)xmalloc(n + 1);
        memcpy(v->sval, st, n);
        v->sval[n] = '\0';
        return v;
    }
    die("Unexpected JSON token");
    return NULL;
}

static JsonVal *json_load_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) die("Failed to open JSON file");
    if (fseek(f, 0, SEEK_END) != 0) die("fseek failed");
    long sz = ftell(f);
    if (sz < 0) die("ftell failed");
    rewind(f);
    char *buf = (char *)xmalloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) die("fread failed");
    buf[sz] = '\0';
    fclose(f);
    JParser jp = { buf };
    JsonVal *root = j_parse_val(&jp);
    j_skip(&jp);
    if (*jp.p != '\0') die("Trailing data in JSON");
    free(buf);
    return root;
}

static const JsonVal *j_get(const JsonVal *obj, const char *key) {
    if (!obj || obj->type != J_OBJ) die("Expected JSON object");
    for (size_t i = 0; i < obj->len; i++) {
        if (strcmp(obj->kvs[i].key, key) == 0) return obj->kvs[i].val;
    }
    fprintf(stderr, "ERROR: Missing JSON key '%s'\n", key);
    exit(1);
}

static const char *j_str(const JsonVal *v) {
    if (!v || v->type != J_STR) die("Expected JSON string");
    return v->sval;
}

static bool j_bool(const JsonVal *v) {
    if (!v || v->type != J_BOOL) die("Expected JSON bool");
    return v->bval;
}

static int64_t j_i64(const JsonVal *v) {
    if (!v || v->type != J_NUM) die("Expected JSON integer");
    const char *s = v->sval;
    if (!*s) die("Empty JSON number");
    const char *p = (*s == '-') ? s + 1 : s;
    if (!*p) die("Invalid JSON integer");
    while (*p) {
        if (*p < '0' || *p > '9') die("Non-integer JSON number");
        p++;
    }
    char *end = NULL;
    long long val = strtoll(s, &end, 10);
    if (!end || *end != '\0') die("Failed parsing JSON int64");
    return (int64_t)val;
}

static void j_bi(BigInt *out, const JsonVal *v) {
    if (!v || v->type != J_NUM) die("Expected JSON integer for BigInt");
    bi_parse_slice(out, v->sval, strlen(v->sval));
}

/* ============================================================================
 * Graded Diagonal Congruence Bareiss & Raw Bareiss Exact PD Checks
 * ============================================================================ */

static void min_sq_root_mult(BigInt *out, const BigInt *den) {
    static const uint32_t small_p[] = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
        41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97
    };
    BigInt res, rem, q;
    bi_init(&res); bi_init(&rem); bi_init(&q);
    bi_set_u64(&res, 1);
    bi_copy(&rem, den);
    for (size_t i = 0; i < sizeof(small_p) / sizeof(small_p[0]); i++) {
        if (bi_is_one(&rem)) break;
        uint32_t p = small_p[i];
        int e = 0;
        for (;;) {
            uint32_t r = bi_divmod_u32(&q, &rem, p);
            if (r != 0) break;
            bi_copy(&rem, &q);
            e++;
        }
        int need = (e + 1) / 2;
        for (int k = 0; k < need; k++) bi_mul_u32(&res, &res, p);
    }
    if (!bi_is_one(&rem)) {
        BigInt rt, sq;
        bi_init(&rt); bi_init(&sq);
        bi_isqrt(&rt, &rem);
        bi_mul(&sq, &rt, &rt);
        if (bi_cmp(&sq, &rem) == 0) bi_mul(&res, &res, &rt);
        else bi_mul(&res, &res, &rem);
        bi_clear(&rt); bi_clear(&sq);
    }
    bi_clear(&rem); bi_clear(&q);
    bi_clear(out);
    *out = res;
}

static bool bareiss_int_pd(int n, BigInt *A, size_t *peak_bits_out) {
    size_t peak = 0;
    for (int i = 0; i < n * n; i++) {
        size_t bl = bi_bitlen(&A[i]);
        if (bl > peak) peak = bl;
    }
    BigInt prev, piv, t1, t2, num;
    bi_init(&prev); bi_init(&piv); bi_init(&t1); bi_init(&t2); bi_init(&num);
    bi_set_u64(&prev, 1);
    bool ok = true;
    for (int k = 0; k < n; k++) {
        bi_copy(&piv, &A[k * n + k]);
        if (piv.sign <= 0) { ok = false; break; }
        for (int i = k + 1; i < n; i++) {
            for (int j = k + 1; j < n; j++) {
                bi_mul(&t1, &A[i * n + j], &piv);
                bi_mul(&t2, &A[i * n + k], &A[k * n + j]);
                bi_sub(&num, &t1, &t2);
                bi_divexact(&A[i * n + j], &num, &prev);
                size_t bl = bi_bitlen(&A[i * n + j]);
                if (bl > peak) peak = bl;
            }
        }
        bi_copy(&prev, &piv);
    }
    bi_clear(&prev); bi_clear(&piv); bi_clear(&t1); bi_clear(&t2); bi_clear(&num);
    if (peak_bits_out) *peak_bits_out = peak;
    return ok;
}

static bool graded_bareiss_is_pd(int n, const BigRat *M, size_t *peak_bits_out) {
    if (n <= 0) return false;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (!br_eq(&M[i * n + j], &M[j * n + i])) die("Asymmetric matrix in PD check");
        }
    }
    BigInt *s_num = (BigInt *)xmalloc((size_t)n * sizeof(BigInt));
    for (int i = 0; i < n; i++) {
        bi_init(&s_num[i]);
        min_sq_root_mult(&s_num[i], &M[i * n + i].den);
    }
    BigInt prod, g, rem;
    bi_init(&prod); bi_init(&g); bi_init(&rem);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            const BigInt *dij = &M[i * n + j].den;
            if (bi_is_one(dij)) continue;
            bi_mul(&prod, &s_num[i], &s_num[j]);
            bi_gcd(&g, dij, &prod);
            bi_divexact(&rem, dij, &g);
            if (!bi_is_one(&rem)) bi_mul(&s_num[j], &s_num[j], &rem);
        }
    }
    BigInt *A = (BigInt *)xmalloc((size_t)(n * n) * sizeof(BigInt));
    for (int i = 0; i < n * n; i++) bi_init(&A[i]);
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            bi_mul(&prod, &s_num[i], &s_num[j]);
            bi_divexact(&rem, &prod, &M[i * n + j].den);
            bi_mul(&A[i * n + j], &M[i * n + j].num, &rem);
        }
    }
    bi_clear(&prod); bi_clear(&g); bi_clear(&rem);
    for (int i = 0; i < n; i++) bi_clear(&s_num[i]);
    free(s_num);

    bool ok = true;
    for (int i = 0; i < n; i++) {
        if (A[i * n + i].sign <= 0) { ok = false; break; }
        size_t shift = bi_ctz(&A[i * n + i]) / 2;
        for (int j = 0; j < n && shift > 0; j++) {
            if (j != i && !bi_is_zero(&A[i * n + j])) {
                size_t v2 = bi_ctz(&A[i * n + j]);
                if (v2 < shift) shift = v2;
            }
        }
        if (shift > 0) {
            for (int j = 0; j < n; j++) {
                if (j == i) {
                    int s = A[i * n + i].sign;
                    bi_shr_abs(&A[i * n + i], &A[i * n + i], 2 * shift);
                    if (A[i * n + i].sign) A[i * n + i].sign = s;
                } else {
                    int s1 = A[i * n + j].sign;
                    bi_shr_abs(&A[i * n + j], &A[i * n + j], shift);
                    if (A[i * n + j].sign) A[i * n + j].sign = s1;
                    int s2 = A[j * n + i].sign;
                    bi_shr_abs(&A[j * n + i], &A[j * n + i], shift);
                    if (A[j * n + i].sign) A[j * n + i].sign = s2;
                }
            }
        }
    }
    if (ok) ok = bareiss_int_pd(n, A, peak_bits_out);
    for (int i = 0; i < n * n; i++) bi_clear(&A[i]);
    free(A);
    return ok;
}

static bool raw_bareiss_is_pd(int n, const BigRat *M, size_t *peak_bits_out) {
    if (n <= 0) return false;
    BigInt L, scale;
    bi_init(&L); bi_init(&scale);
    bi_set_u64(&L, 1);
    for (int i = 0; i < n * n; i++) bi_lcm(&L, &L, &M[i].den);
    BigInt *A = (BigInt *)xmalloc((size_t)(n * n) * sizeof(BigInt));
    for (int i = 0; i < n * n; i++) {
        bi_init(&A[i]);
        bi_divexact(&scale, &L, &M[i].den);
        bi_mul(&A[i], &M[i].num, &scale);
    }
    bi_clear(&L); bi_clear(&scale);
    bool ok = bareiss_int_pd(n, A, peak_bits_out);
    for (int i = 0; i < n * n; i++) bi_clear(&A[i]);
    free(A);
    return ok;
}

/* ============================================================================
 * 1. Exact O(dx) x O(dy) Weyl-Algebra Engine
 * ============================================================================ */

typedef struct {
    int a, b, c, kd; /* kd == -1 for scalar, 0 or 1 for vector */
} Mon1;

typedef struct {
    Mon1 x, y;
} Mon2;

typedef struct {
    Mon1 m;
    BigRat v;
} Term1;

typedef struct {
    Term1 *t;
    size_t n, cap;
} Poly1;

typedef struct {
    Mon2 m;
    BigRat v;
} Term2;

typedef struct {
    Term2 *t;
    size_t n, cap;
} Poly2;

static int cmp_mon1(const Mon1 *p, const Mon1 *q) {
    if (p->a != q->a) return (p->a < q->a) ? -1 : 1;
    if (p->b != q->b) return (p->b < q->b) ? -1 : 1;
    if (p->c != q->c) return (p->c < q->c) ? -1 : 1;
    if (p->kd != q->kd) return (p->kd < q->kd) ? -1 : 1;
    return 0;
}

static int cmp_mon2(const Mon2 *p, const Mon2 *q) {
    int cx = cmp_mon1(&p->x, &q->x);
    return cx ? cx : cmp_mon1(&p->y, &q->y);
}

static void p1_init(Poly1 *p) { p->t = NULL; p->n = 0; p->cap = 0; }
static void p1_clear(Poly1 *p) {
    for (size_t i = 0; i < p->n; i++) br_clear(&p->t[i].v);
    free(p->t);
    p->t = NULL; p->n = 0; p->cap = 0;
}

static void p1_add_term(Poly1 *p, Mon1 m, const BigRat *v) {
    if (br_is_zero(v)) return;
    size_t lo = 0, hi = p->n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int c = cmp_mon1(&p->t[mid].m, &m);
        if (c == 0) {
            br_add(&p->t[mid].v, &p->t[mid].v, v);
            if (br_is_zero(&p->t[mid].v)) {
                br_clear(&p->t[mid].v);
                memmove(&p->t[mid], &p->t[mid + 1], (p->n - mid - 1) * sizeof(Term1));
                p->n--;
            }
            return;
        }
        if (c < 0) lo = mid + 1;
        else hi = mid;
    }
    if (p->n == p->cap) {
        p->cap = p->cap ? p->cap * 2 : 8;
        p->t = (Term1 *)xrealloc(p->t, p->cap * sizeof(Term1));
    }
    memmove(&p->t[lo + 1], &p->t[lo], (p->n - lo) * sizeof(Term1));
    p->t[lo].m = m;
    br_init(&p->t[lo].v);
    br_copy(&p->t[lo].v, v);
    p->n++;
}

static void p1_add_scaled(Poly1 *dst, const Poly1 *src, const BigRat *sc) {
    if (br_is_zero(sc)) return;
    BigRat prod;
    br_init(&prod);
    for (size_t i = 0; i < src->n; i++) {
        br_mul(&prod, &src->t[i].v, sc);
        p1_add_term(dst, src->t[i].m, &prod);
    }
    br_clear(&prod);
}

static void p2_init(Poly2 *p) { p->t = NULL; p->n = 0; p->cap = 0; }
static void p2_clear(Poly2 *p) {
    for (size_t i = 0; i < p->n; i++) br_clear(&p->t[i].v);
    free(p->t);
    p->t = NULL; p->n = 0; p->cap = 0;
}

static void p2_add_term(Poly2 *p, Mon2 m, const BigRat *v) {
    if (br_is_zero(v)) return;
    size_t lo = 0, hi = p->n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int c = cmp_mon2(&p->t[mid].m, &m);
        if (c == 0) {
            br_add(&p->t[mid].v, &p->t[mid].v, v);
            if (br_is_zero(&p->t[mid].v)) {
                br_clear(&p->t[mid].v);
                memmove(&p->t[mid], &p->t[mid + 1], (p->n - mid - 1) * sizeof(Term2));
                p->n--;
            }
            return;
        }
        if (c < 0) lo = mid + 1;
        else hi = mid;
    }
    if (p->n == p->cap) {
        p->cap = p->cap ? p->cap * 2 : 8;
        p->t = (Term2 *)xrealloc(p->t, p->cap * sizeof(Term2));
    }
    memmove(&p->t[lo + 1], &p->t[lo], (p->n - lo) * sizeof(Term2));
    p->t[lo].m = m;
    br_init(&p->t[lo].v);
    br_copy(&p->t[lo].v, v);
    p->n++;
}

static void p2_add_scaled(Poly2 *dst, const Poly2 *src, const BigRat *sc) {
    if (br_is_zero(sc)) return;
    BigRat prod;
    br_init(&prod);
    for (size_t i = 0; i < src->n; i++) {
        br_mul(&prod, &src->t[i].v, sc);
        p2_add_term(dst, src->t[i].m, &prod);
    }
    br_clear(&prod);
}

static bool p2_eq(const Poly2 *a, const Poly2 *b) {
    if (a->n != b->n) return false;
    for (size_t i = 0; i < a->n; i++) {
        if (cmp_mon2(&a->t[i].m, &b->t[i].m) != 0) return false;
        if (!br_eq(&a->t[i].v, &b->t[i].v)) return false;
    }
    return true;
}

static void p2_reduce_sym(Poly2 *out, const Poly2 *in, bool sym_xy) {
    p2_clear(out);
    for (size_t i = 0; i < in->n; i++) {
        Mon2 m = in->t[i].m;
        if (sym_xy && cmp_mon1(&m.y, &m.x) < 0) {
            Mon1 tmp = m.x; m.x = m.y; m.y = tmp;
        }
        p2_add_term(out, m, &in->t[i].v);
    }
}

static void mul_U_left(Poly1 *out, const Poly1 *p) {
    Poly1 res;
    p1_init(&res);
    BigRat tmp;
    br_init(&tmp);
    for (size_t i = 0; i < p->n; i++) {
        Mon1 m = p->t[i].m;
        Mon1 k1 = { m.a, m.b + 1, m.c, -1 };
        p1_add_term(&res, k1, &p->t[i].v);
        if (m.a > 0) {
            br_mul_i64(&tmp, &p->t[i].v, 2 * (int64_t)m.a);
            p1_add_term(&res, m, &tmp);
        }
    }
    br_clear(&tmp);
    p1_clear(out);
    *out = res;
}

static void mul_K_left(Poly1 *out, const Poly1 *p, int d) {
    Poly1 res;
    p1_init(&res);
    BigRat tmp;
    br_init(&tmp);
    for (size_t i = 0; i < p->n; i++) {
        Mon1 m = p->t[i].m;
        int64_t binom = 1;
        for (int j = 0; j <= m.b; j++) {
            int64_t fac = binom * ((int64_t)1 << (m.b - j));
            br_mul_i64(&tmp, &p->t[i].v, fac);
            Mon1 key = { m.a, j, m.c + 1, -1 };
            p1_add_term(&res, key, &tmp);
            binom = binom * (m.b - j) / (j + 1);
        }
        if (m.a >= 1) {
            br_mul_i64(&tmp, &p->t[i].v, -4 * (int64_t)m.a);
            Mon1 ku = { m.a - 1, m.b + 1, m.c, -1 };
            p1_add_term(&res, ku, &tmp);
            int64_t cfac = -(4 * (int64_t)m.a * (m.a - 1) + 2 * (int64_t)d * m.a);
            br_mul_i64(&tmp, &p->t[i].v, cfac);
            Mon1 kc = { m.a - 1, m.b, m.c, -1 };
            p1_add_term(&res, kc, &tmp);
        }
    }
    br_clear(&tmp);
    p1_clear(out);
    *out = res;
}

static void mul_s1(Poly1 *out, const Poly1 *p1, const Poly1 *p2, int d) {
    Poly1 res;
    p1_init(&res);
    BigRat one;
    br_init(&one);
    br_set_i64(&one, 1, 1);
    for (size_t i = 0; i < p1->n; i++) {
        Mon1 m = p1->t[i].m;
        Poly1 cur;
        p1_init(&cur);
        p1_add_scaled(&cur, p2, &p1->t[i].v);
        for (int k = 0; k < m.c; k++) mul_K_left(&cur, &cur, d);
        for (int k = 0; k < m.b; k++) mul_U_left(&cur, &cur);
        if (m.a > 0) {
            for (size_t j = 0; j < cur.n; j++) cur.t[j].m.a += m.a;
        }
        p1_add_scaled(&res, &cur, &one);
        p1_clear(&cur);
    }
    br_clear(&one);
    p1_clear(out);
    *out = res;
}

static void dag_s1(Poly1 *out, const Poly1 *p, int d) {
    Poly1 res;
    p1_init(&res);
    BigRat one, neg1, negd;
    br_init(&one); br_init(&neg1); br_init(&negd);
    br_set_i64(&one, 1, 1);
    br_set_i64(&neg1, -1, 1);
    br_set_i64(&negd, -d, 1);
    for (size_t i = 0; i < p->n; i++) {
        Mon1 m = p->t[i].m;
        Poly1 cur;
        p1_init(&cur);
        Mon1 base = { m.a, 0, 0, -1 };
        p1_add_term(&cur, base, &p->t[i].v);
        for (int k = 0; k < m.b; k++) {
            Poly1 ucur, nxt;
            p1_init(&ucur); p1_init(&nxt);
            mul_U_left(&ucur, &cur);
            p1_add_scaled(&nxt, &ucur, &neg1);
            p1_add_scaled(&nxt, &cur, &negd);
            p1_clear(&ucur);
            p1_clear(&cur);
            cur = nxt;
        }
        for (int k = 0; k < m.c; k++) mul_K_left(&cur, &cur, d);
        p1_add_scaled(&res, &cur, &one);
        p1_clear(&cur);
    }
    br_clear(&one); br_clear(&neg1); br_clear(&negd);
    p1_clear(out);
    *out = res;
}

static void mul_sv1(Poly1 *out, const Poly1 *ps, const Poly1 *pv, int d) {
    Poly1 res;
    p1_init(&res);
    for (int kind = 0; kind <= 1; kind++) {
        Poly1 sub, prod;
        p1_init(&sub); p1_init(&prod);
        for (size_t i = 0; i < pv->n; i++) {
            if (pv->t[i].m.kd == kind) {
                Mon1 ms = { pv->t[i].m.a, pv->t[i].m.b, pv->t[i].m.c, -1 };
                p1_add_term(&sub, ms, &pv->t[i].v);
            }
        }
        if (sub.n > 0) {
            mul_s1(&prod, ps, &sub, d);
            for (size_t i = 0; i < prod.n; i++) {
                Mon1 mv = { prod.t[i].m.a, prod.t[i].m.b, prod.t[i].m.c, kind };
                p1_add_term(&res, mv, &prod.t[i].v);
            }
        }
        p1_clear(&sub); p1_clear(&prod);
    }
    p1_clear(out);
    *out = res;
}

static void push_v_left_past_s(Poly1 *out, int kind, const Poly1 *ps) {
    Poly1 res;
    p1_init(&res);
    BigRat c1, c2;
    br_init(&c1); br_init(&c2);
    for (size_t i = 0; i < ps->n; i++) {
        Mon1 m = ps->t[i].m;
        if (kind == 0) {
            int64_t binom = 1;
            for (int j = 0; j <= m.b; j++) {
                int64_t sgn = ((m.b - j) % 2 == 1) ? -1 : 1;
                br_mul_i64(&c1, &ps->t[i].v, binom * sgn);
                Mon1 k0 = { m.a, j, m.c, 0 };
                p1_add_term(&res, k0, &c1);
                if (m.c >= 1) {
                    br_mul_i64(&c2, &c1, 2 * (int64_t)m.c);
                    Mon1 k1 = { m.a, j, m.c - 1, 1 };
                    p1_add_term(&res, k1, &c2);
                }
                binom = binom * (m.b - j) / (j + 1);
            }
        } else {
            int64_t binom = 1;
            for (int j = 0; j <= m.b; j++) {
                br_mul_i64(&c1, &ps->t[i].v, binom);
                Mon1 k1 = { m.a, j, m.c, 1 };
                p1_add_term(&res, k1, &c1);
                binom = binom * (m.b - j) / (j + 1);
            }
            if (m.a >= 1) {
                binom = 1;
                for (int j = 0; j <= m.b; j++) {
                    int64_t sgn = ((m.b - j) % 2 == 1) ? -1 : 1;
                    br_mul_i64(&c1, &ps->t[i].v, 2 * (int64_t)m.a * binom * sgn);
                    Mon1 k0 = { m.a - 1, j, m.c, 0 };
                    p1_add_term(&res, k0, &c1);
                    if (m.c >= 1) {
                        br_mul_i64(&c2, &c1, 2 * (int64_t)m.c);
                        Mon1 k1 = { m.a - 1, j, m.c - 1, 1 };
                        p1_add_term(&res, k1, &c2);
                    }
                    binom = binom * (m.b - j) / (j + 1);
                }
            }
        }
    }
    br_clear(&c1); br_clear(&c2);
    p1_clear(out);
    *out = res;
}

static void mul_vs1(Poly1 *out, const Poly1 *pv, const Poly1 *ps, int d) {
    Poly1 res;
    p1_init(&res);
    BigRat one;
    br_init(&one);
    br_set_i64(&one, 1, 1);
    for (int kind = 0; kind <= 1; kind++) {
        Poly1 sub, pushed, prod;
        p1_init(&sub); p1_init(&pushed); p1_init(&prod);
        for (size_t i = 0; i < pv->n; i++) {
            if (pv->t[i].m.kd == kind) {
                Mon1 ms = { pv->t[i].m.a, pv->t[i].m.b, pv->t[i].m.c, -1 };
                p1_add_term(&sub, ms, &pv->t[i].v);
            }
        }
        if (sub.n > 0) {
            push_v_left_past_s(&pushed, kind, ps);
            mul_sv1(&prod, &sub, &pushed, d);
            p1_add_scaled(&res, &prod, &one);
        }
        p1_clear(&sub); p1_clear(&pushed); p1_clear(&prod);
    }
    br_clear(&one);
    p1_clear(out);
    *out = res;
}

static void inner_vv1(Poly1 *out, const Poly1 *pv1, const Poly1 *pv2, int d) {
    Poly1 res;
    p1_init(&res);
    BigRat one, neg1, df;
    br_init(&one); br_init(&neg1); br_init(&df);
    br_set_i64(&one, 1, 1);
    br_set_i64(&neg1, -1, 1);
    br_set_i64(&df, d, 1);
    for (int k1 = 0; k1 <= 1; k1++) {
        Poly1 sub1, s1dag;
        p1_init(&sub1); p1_init(&s1dag);
        for (size_t i = 0; i < pv1->n; i++) {
            if (pv1->t[i].m.kd == k1) {
                Mon1 ms = { pv1->t[i].m.a, pv1->t[i].m.b, pv1->t[i].m.c, -1 };
                p1_add_term(&sub1, ms, &pv1->t[i].v);
            }
        }
        if (sub1.n == 0) { p1_clear(&sub1); continue; }
        dag_s1(&s1dag, &sub1, d);
        const BigRat *sgn1 = (k1 == 0) ? &one : &neg1;
        for (int k2 = 0; k2 <= 1; k2++) {
            Poly1 sub2, mid, pushed;
            p1_init(&sub2); p1_init(&mid); p1_init(&pushed);
            for (size_t i = 0; i < pv2->n; i++) {
                if (pv2->t[i].m.kd == k2) {
                    Mon1 ms = { pv2->t[i].m.a, pv2->t[i].m.b, pv2->t[i].m.c, -1 };
                    p1_add_term(&sub2, ms, &pv2->t[i].v);
                }
            }
            if (sub2.n == 0) { p1_clear(&sub2); continue; }
            mul_s1(&mid, &s1dag, &sub2, d);
            push_v_left_past_s(&pushed, k1, &mid);
            for (int kp = 0; kp <= 1; kp++) {
                Poly1 tk, contr, prod;
                p1_init(&tk); p1_init(&contr); p1_init(&prod);
                BigRat sv;
                br_init(&sv);
                for (size_t i = 0; i < pushed.n; i++) {
                    if (pushed.t[i].m.kd == kp) {
                        Mon1 ms = { pushed.t[i].m.a, pushed.t[i].m.b, pushed.t[i].m.c, -1 };
                        br_mul(&sv, &pushed.t[i].v, sgn1);
                        p1_add_term(&tk, ms, &sv);
                    }
                }
                br_clear(&sv);
                if (tk.n > 0) {
                    if (kp == 0 && k2 == 0) {
                        Mon1 m = { 1, 0, 0, -1 }; p1_add_term(&contr, m, &one);
                    } else if (kp == 0 && k2 == 1) {
                        Mon1 m = { 0, 1, 0, -1 }; p1_add_term(&contr, m, &one);
                    } else if (kp == 1 && k2 == 0) {
                        Mon1 m1 = { 0, 1, 0, -1 }; p1_add_term(&contr, m1, &one);
                        Mon1 m0 = { 0, 0, 0, -1 }; p1_add_term(&contr, m0, &df);
                    } else {
                        Mon1 m = { 0, 0, 1, -1 }; p1_add_term(&contr, m, &neg1);
                    }
                    mul_s1(&prod, &tk, &contr, d);
                    p1_add_scaled(&res, &prod, &one);
                }
                p1_clear(&tk); p1_clear(&contr); p1_clear(&prod);
            }
            p1_clear(&sub2); p1_clear(&mid); p1_clear(&pushed);
        }
        p1_clear(&sub1); p1_clear(&s1dag);
    }
    br_clear(&one); br_clear(&neg1); br_clear(&df);
    p1_clear(out);
    *out = res;
}

static void inner_1d(Poly1 *out, const Poly1 *p1, const Poly1 *p2, bool is_v, int d) {
    if (is_v) {
        inner_vv1(out, p1, p2, d);
    } else {
        Poly1 d1;
        p1_init(&d1);
        dag_s1(&d1, p1, d);
        mul_s1(out, &d1, p2, d);
        p1_clear(&d1);
    }
}

static void tensor_add_p2(Poly2 *out, const Poly1 *px, const Poly1 *py, const BigRat *c) {
    BigRat t1, t2;
    br_init(&t1); br_init(&t2);
    for (size_t i = 0; i < px->n; i++) {
        br_mul(&t1, c, &px->t[i].v);
        for (size_t j = 0; j < py->n; j++) {
            br_mul(&t2, &t1, &py->t[j].v);
            Mon2 m = { px->t[i].m, py->t[j].m };
            p2_add_term(out, m, &t2);
        }
    }
    br_clear(&t1); br_clear(&t2);
}

static void mul_op2_left_s(Poly2 *out, const Poly2 *H, const Poly2 *op, int tx, int ty, int dx, int dy) {
    Poly2 res;
    p2_init(&res);
    BigRat one, c;
    br_init(&one); br_init(&c);
    br_set_i64(&one, 1, 1);
    for (size_t i = 0; i < H->n; i++) {
        for (size_t j = 0; j < op->n; j++) {
            Poly1 hx, hy, ox, oy, px, py;
            p1_init(&hx); p1_init(&hy); p1_init(&ox); p1_init(&oy);
            p1_init(&px); p1_init(&py);
            p1_add_term(&hx, H->t[i].m.x, &one);
            p1_add_term(&hy, H->t[i].m.y, &one);
            p1_add_term(&ox, op->t[j].m.x, &one);
            p1_add_term(&oy, op->t[j].m.y, &one);
            if (tx) mul_sv1(&px, &hx, &ox, dx); else mul_s1(&px, &hx, &ox, dx);
            if (ty) mul_sv1(&py, &hy, &oy, dy); else mul_s1(&py, &hy, &oy, dy);
            br_mul(&c, &H->t[i].v, &op->t[j].v);
            tensor_add_p2(&res, &px, &py, &c);
            p1_clear(&hx); p1_clear(&hy); p1_clear(&ox); p1_clear(&oy);
            p1_clear(&px); p1_clear(&py);
        }
    }
    br_clear(&one); br_clear(&c);
    p2_clear(out);
    *out = res;
}

static void mul_op2_right_s(Poly2 *out, const Poly2 *op, const Poly2 *H, int tx, int ty, int dx, int dy) {
    Poly2 res;
    p2_init(&res);
    BigRat one, c;
    br_init(&one); br_init(&c);
    br_set_i64(&one, 1, 1);
    for (size_t i = 0; i < op->n; i++) {
        for (size_t j = 0; j < H->n; j++) {
            Poly1 ox, oy, hx, hy, px, py;
            p1_init(&ox); p1_init(&oy); p1_init(&hx); p1_init(&hy);
            p1_init(&px); p1_init(&py);
            p1_add_term(&ox, op->t[i].m.x, &one);
            p1_add_term(&oy, op->t[i].m.y, &one);
            p1_add_term(&hx, H->t[j].m.x, &one);
            p1_add_term(&hy, H->t[j].m.y, &one);
            if (tx) mul_vs1(&px, &ox, &hx, dx); else mul_s1(&px, &ox, &hx, dx);
            if (ty) mul_vs1(&py, &oy, &hy, dy); else mul_s1(&py, &oy, &hy, dy);
            br_mul(&c, &op->t[i].v, &H->t[j].v);
            tensor_add_p2(&res, &px, &py, &c);
            p1_clear(&ox); p1_clear(&oy); p1_clear(&hx); p1_clear(&hy);
            p1_clear(&px); p1_clear(&py);
        }
    }
    br_clear(&one); br_clear(&c);
    p2_clear(out);
    *out = res;
}

static void dag_s2(Poly2 *out, const Poly2 *p, int dx, int dy) {
    Poly2 res;
    p2_init(&res);
    BigRat one;
    br_init(&one);
    br_set_i64(&one, 1, 1);
    for (size_t i = 0; i < p->n; i++) {
        Poly1 mx, my, px, py;
        p1_init(&mx); p1_init(&my); p1_init(&px); p1_init(&py);
        p1_add_term(&mx, p->t[i].m.x, &one);
        p1_add_term(&my, p->t[i].m.y, &one);
        dag_s1(&px, &mx, dx);
        dag_s1(&py, &my, dy);
        tensor_add_p2(&res, &px, &py, &p->t[i].v);
        p1_clear(&mx); p1_clear(&my); p1_clear(&px); p1_clear(&py);
    }
    br_clear(&one);
    p2_clear(out);
    *out = res;
}

static void inner_op2(Poly2 *out, const Poly2 *op1, const Poly2 *op2, int tx, int ty, int dx, int dy) {
    Poly2 res;
    p2_init(&res);
    BigRat one, c;
    br_init(&one); br_init(&c);
    br_set_i64(&one, 1, 1);
    for (size_t i = 0; i < op1->n; i++) {
        for (size_t j = 0; j < op2->n; j++) {
            Poly1 a1x, a1y, a2x, a2y, px, py;
            p1_init(&a1x); p1_init(&a1y); p1_init(&a2x); p1_init(&a2y);
            p1_init(&px); p1_init(&py);
            p1_add_term(&a1x, op1->t[i].m.x, &one);
            p1_add_term(&a1y, op1->t[i].m.y, &one);
            p1_add_term(&a2x, op2->t[j].m.x, &one);
            p1_add_term(&a2y, op2->t[j].m.y, &one);
            inner_1d(&px, &a1x, &a2x, tx == 1, dx);
            inner_1d(&py, &a1y, &a2y, ty == 1, dy);
            br_mul(&c, &op1->t[i].v, &op2->t[j].v);
            tensor_add_p2(&res, &px, &py, &c);
            p1_clear(&a1x); p1_clear(&a1y); p1_clear(&a2x); p1_clear(&a2y);
            p1_clear(&px); p1_clear(&py);
        }
    }
    br_clear(&one); br_clear(&c);
    p2_clear(out);
    *out = res;
}

static void parse_poly2(Poly2 *out, const JsonVal *arr, int tx, int ty) {
    if (!arr || arr->type != J_ARR) die("Expected JSON array for Weyl polynomial");
    size_t ex_x = (tx == 1) ? 4 : 3;
    size_t ex_y = (ty == 1) ? 4 : 3;
    p2_clear(out);
    BigRat v;
    br_init(&v);
    for (size_t i = 0; i < arr->len; i++) {
        const JsonVal *item = arr->items[i];
        if (item->type != J_ARR || item->len != 3) die("Invalid Weyl polynomial term");
        const JsonVal *jx = item->items[0], *jy = item->items[1];
        if (jx->type != J_ARR || jx->len != ex_x || jy->type != J_ARR || jy->len != ex_y)
            die("Monomial arity mismatch");
        Mon2 m;
        m.x.a = (int)j_i64(jx->items[0]);
        m.x.b = (int)j_i64(jx->items[1]);
        m.x.c = (int)j_i64(jx->items[2]);
        m.x.kd = (tx == 1) ? (int)j_i64(jx->items[3]) : -1;
        m.y.a = (int)j_i64(jy->items[0]);
        m.y.b = (int)j_i64(jy->items[1]);
        m.y.c = (int)j_i64(jy->items[2]);
        m.y.kd = (ty == 1) ? (int)j_i64(jy->items[3]) : -1;
        if (m.x.a < 0 || m.x.b < 0 || m.x.c < 0 || m.y.a < 0 || m.y.b < 0 || m.y.c < 0)
            die("Negative Weyl exponent");
        if (tx == 1 && m.x.kd != 0 && m.x.kd != 1) die("Invalid x vector kind");
        if (ty == 1 && m.y.kd != 0 && m.y.kd != 1) die("Invalid y vector kind");
        br_parse(&v, j_str(item->items[2]));
        p2_add_term(out, m, &v);
    }
    br_clear(&v);
}

static void mat_mul_br(int r, int k, int c, BigRat *out, const BigRat *A, const BigRat *B) {
    for (int i = 0; i < r * c; i++) br_set_zero(&out[i]);
    BigRat prod;
    br_init(&prod);
    for (int i = 0; i < r; i++) {
        for (int t = 0; t < k; t++) {
            const BigRat *a = &A[i * k + t];
            if (br_is_zero(a)) continue;
            for (int j = 0; j < c; j++) {
                const BigRat *b = &B[t * c + j];
                if (br_is_zero(b)) continue;
                br_mul(&prod, a, b);
                br_add(&out[i * c + j], &out[i * c + j], &prod);
            }
        }
    }
    br_clear(&prod);
}

static void verify_weyl_sector(
    const JsonVal *sec, int exp_dx, int exp_dy, bool exp_sym_xy, const Poly2 *exp_H,
    BigRat *E_lb_out, int *n_blocks_out
) {
    int dx = (int)j_i64(j_get(sec, "dx"));
    int dy = (int)j_i64(j_get(sec, "dy"));
    bool sym_xy = j_bool(j_get(sec, "sym_xy"));
    if (dx != exp_dx || dy != exp_dy || sym_xy != exp_sym_xy)
        die("Weyl sector metadata mismatch");

    Poly2 H_op;
    p2_init(&H_op);
    parse_poly2(&H_op, j_get(sec, "H_terms"), 0, 0);
    if (!p2_eq(&H_op, exp_H)) die("Weyl sector Hamiltonian mismatch");

    BigRat E_lb, neg_E_lb, neg1, one;
    br_init(&E_lb); br_init(&neg_E_lb); br_init(&neg1); br_init(&one);
    br_parse(&E_lb, j_str(j_get(sec, "E_lb")));
    br_copy(&neg_E_lb, &E_lb); br_neg(&neg_E_lb);
    br_set_i64(&neg1, -1, 1);
    br_set_i64(&one, 1, 1);

    Poly2 R;
    p2_init(&R);
    p2_reduce_sym(&R, &H_op, sym_xy);
    Mon2 id_m = { {0, 0, 0, -1}, {0, 0, 0, -1} };
    p2_add_term(&R, id_m, &neg_E_lb);

    const JsonVal *blocks = j_get(sec, "blocks");
    if (blocks->type != J_ARR || blocks->len == 0) die("Weyl sector has no blocks");

    for (size_t bi = 0; bi < blocks->len; bi++) {
        const JsonVal *blk = blocks->items[bi];
        const char *kind = j_str(j_get(blk, "kind"));
        bool is_K = (strcmp(kind, "K") == 0);
        if (!is_K && strcmp(kind, "M") != 0) die("Invalid block kind");
        int tx = (int)j_i64(j_get(blk, "tx"));
        int ty = (int)j_i64(j_get(blk, "ty"));
        if ((tx != 0 && tx != 1) || (ty != 0 && ty != 1)) die("Invalid tx/ty");

        const JsonVal *jops = j_get(blk, "ops");
        const JsonVal *jQ = j_get(blk, "Q");
        const JsonVal *jYt = j_get(blk, "Yt");
        if (jops->type != J_ARR || jQ->type != J_ARR || jYt->type != J_ARR)
            die("Invalid block arrays");
        int n = (int)jops->len;
        int d = (int)jYt->len;
        if (n <= 0 || d <= 0 || (int)jQ->len != n) die("Block Q/Yt/ops size mismatch");

        Poly2 *ops = (Poly2 *)xmalloc((size_t)n * sizeof(Poly2));
        for (int i = 0; i < n; i++) {
            p2_init(&ops[i]);
            parse_poly2(&ops[i], jops->items[i], tx, ty);
        }

        BigRat *Q = (BigRat *)xmalloc((size_t)(n * d) * sizeof(BigRat));
        BigRat *Qt = (BigRat *)xmalloc((size_t)(d * n) * sizeof(BigRat));
        BigRat *Yt = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
        for (int i = 0; i < n * d; i++) { br_init(&Q[i]); br_init(&Qt[i]); }
        for (int i = 0; i < d * d; i++) br_init(&Yt[i]);

        for (int i = 0; i < n; i++) {
            if (jQ->items[i]->type != J_ARR || (int)jQ->items[i]->len != d) die("Q row size mismatch");
            for (int j = 0; j < d; j++) {
                br_parse(&Q[i * d + j], j_str(jQ->items[i]->items[j]));
                br_copy(&Qt[j * n + i], &Q[i * d + j]);
            }
        }
        for (int i = 0; i < d; i++) {
            if (jYt->items[i]->type != J_ARR || (int)jYt->items[i]->len != d) die("Yt row size mismatch");
            for (int j = 0; j < d; j++) br_parse(&Yt[i * d + j], j_str(jYt->items[i]->items[j]));
        }

        if (!graded_bareiss_is_pd(d, Yt, NULL)) die("Yt failed exact PD check");

        BigRat *QYt = (BigRat *)xmalloc((size_t)(n * d) * sizeof(BigRat));
        BigRat *Yb = (BigRat *)xmalloc((size_t)(n * n) * sizeof(BigRat));
        for (int i = 0; i < n * d; i++) br_init(&QYt[i]);
        for (int i = 0; i < n * n; i++) br_init(&Yb[i]);
        mat_mul_br(n, d, d, QYt, Q, Yt);
        mat_mul_br(n, d, n, Yb, QYt, Qt);

        Poly2 *comms = NULL;
        if (is_K) {
            comms = (Poly2 *)xmalloc((size_t)n * sizeof(Poly2));
            for (int i = 0; i < n; i++) {
                p2_init(&comms[i]);
                Poly2 lf, rt;
                p2_init(&lf); p2_init(&rt);
                mul_op2_left_s(&lf, &H_op, &ops[i], tx, ty, dx, dy);
                mul_op2_right_s(&rt, &ops[i], &H_op, tx, ty, dx, dy);
                p2_add_scaled(&comms[i], &lf, &one);
                p2_add_scaled(&comms[i], &rt, &neg1);
                p2_clear(&lf); p2_clear(&rt);
            }
        }

        BigRat neg_y;
        br_init(&neg_y);
        for (int i = 0; i < n; i++) {
            if (!br_is_zero(&Yb[i * n + i])) {
                Poly2 raw, red;
                p2_init(&raw); p2_init(&red);
                inner_op2(&raw, &ops[i], is_K ? &comms[i] : &ops[i], tx, ty, dx, dy);
                p2_reduce_sym(&red, &raw, sym_xy);
                br_copy(&neg_y, &Yb[i * n + i]); br_neg(&neg_y);
                p2_add_scaled(&R, &red, &neg_y);
                p2_clear(&raw); p2_clear(&red);
            }
            for (int j = i + 1; j < n; j++) {
                if (!br_is_zero(&Yb[i * n + j])) {
                    Poly2 r1, r2, s1, s2;
                    p2_init(&r1); p2_init(&r2); p2_init(&s1); p2_init(&s2);
                    inner_op2(&r1, &ops[i], is_K ? &comms[j] : &ops[j], tx, ty, dx, dy);
                    inner_op2(&r2, &ops[j], is_K ? &comms[i] : &ops[i], tx, ty, dx, dy);
                    p2_reduce_sym(&s1, &r1, sym_xy);
                    p2_reduce_sym(&s2, &r2, sym_xy);
                    br_copy(&neg_y, &Yb[i * n + j]); br_neg(&neg_y);
                    p2_add_scaled(&R, &s1, &neg_y);
                    p2_add_scaled(&R, &s2, &neg_y);
                    p2_clear(&r1); p2_clear(&r2); p2_clear(&s1); p2_clear(&s2);
                }
            }
        }
        br_clear(&neg_y);

        if (comms) {
            for (int i = 0; i < n; i++) p2_clear(&comms[i]);
            free(comms);
        }
        for (int i = 0; i < n; i++) p2_clear(&ops[i]);
        free(ops);
        for (int i = 0; i < n * d; i++) { br_clear(&Q[i]); br_clear(&Qt[i]); br_clear(&QYt[i]); }
        for (int i = 0; i < d * d; i++) br_clear(&Yt[i]);
        for (int i = 0; i < n * n; i++) br_clear(&Yb[i]);
        free(Q); free(Qt); free(Yt); free(QYt); free(Yb);
    }

    Poly2 S_poly, Ax_poly, Ay_poly, cas_x, cas_y;
    p2_init(&S_poly); p2_init(&Ax_poly); p2_init(&Ay_poly);
    p2_init(&cas_x); p2_init(&cas_y);
    parse_poly2(&S_poly, j_get(sec, "S"), 0, 0);
    parse_poly2(&Ax_poly, j_get(sec, "Ax"), 0, 0);
    parse_poly2(&Ay_poly, j_get(sec, "Ay"), 0, 0);

    BigRat cx_c, cy_c;
    br_init(&cx_c); br_init(&cy_c);
    br_set_i64(&cx_c, dx - 2, 1);
    br_set_i64(&cy_c, dy - 2, 1);
    Mon2 cx1 = {{1, 0, 1, -1}, {0, 0, 0, -1}};
    Mon2 cx2 = {{0, 2, 0, -1}, {0, 0, 0, -1}};
    Mon2 cx3 = {{0, 1, 0, -1}, {0, 0, 0, -1}};
    p2_add_term(&cas_x, cx1, &one);
    p2_add_term(&cas_x, cx2, &one);
    p2_add_term(&cas_x, cx3, &cx_c);
    Mon2 cy1 = {{0, 0, 0, -1}, {1, 0, 1, -1}};
    Mon2 cy2 = {{0, 0, 0, -1}, {0, 2, 0, -1}};
    Mon2 cy3 = {{0, 0, 0, -1}, {0, 1, 0, -1}};
    p2_add_term(&cas_y, cy1, &one);
    p2_add_term(&cas_y, cy2, &one);
    p2_add_term(&cas_y, cy3, &cy_c);
    br_clear(&cx_c); br_clear(&cy_c);

    if (S_poly.n > 0) {
        Poly2 lf, rt, diff, red;
        p2_init(&lf); p2_init(&rt); p2_init(&diff); p2_init(&red);
        mul_op2_left_s(&lf, &H_op, &S_poly, 0, 0, dx, dy);
        mul_op2_right_s(&rt, &S_poly, &H_op, 0, 0, dx, dy);
        p2_add_scaled(&diff, &lf, &one);
        p2_add_scaled(&diff, &rt, &neg1);
        p2_reduce_sym(&red, &diff, sym_xy);
        p2_add_scaled(&R, &red, &neg1);
        p2_clear(&lf); p2_clear(&rt); p2_clear(&diff); p2_clear(&red);
    }
    if (Ax_poly.n > 0) {
        Poly2 px, red;
        p2_init(&px); p2_init(&red);
        mul_op2_right_s(&px, &Ax_poly, &cas_x, 0, 0, dx, dy);
        p2_reduce_sym(&red, &px, sym_xy);
        p2_add_scaled(&R, &red, &neg1);
        p2_clear(&px); p2_clear(&red);
    }
    if (Ay_poly.n > 0) {
        Poly2 py, red;
        p2_init(&py); p2_init(&red);
        mul_op2_right_s(&py, &Ay_poly, &cas_y, 0, 0, dx, dy);
        p2_reduce_sym(&red, &py, sym_xy);
        p2_add_scaled(&R, &red, &neg1);
        p2_clear(&py); p2_clear(&red);
    }

    Poly2 Ddag_raw, Ddag, resid;
    p2_init(&Ddag_raw); p2_init(&Ddag); p2_init(&resid);
    dag_s2(&Ddag_raw, &R, dx, dy);
    p2_reduce_sym(&Ddag, &Ddag_raw, sym_xy);
    p2_add_scaled(&resid, &R, &one);
    p2_add_scaled(&resid, &Ddag, &one);
    if (resid.n != 0) die("Weyl-algebra dual identity D + D^dagger == 0 failed");

    br_copy(E_lb_out, &E_lb);
    *n_blocks_out = (int)blocks->len;

    p2_clear(&H_op); p2_clear(&R); p2_clear(&S_poly); p2_clear(&Ax_poly); p2_clear(&Ay_poly);
    p2_clear(&cas_x); p2_clear(&cas_y); p2_clear(&Ddag_raw); p2_clear(&Ddag); p2_clear(&resid);
    br_clear(&E_lb); br_clear(&neg_E_lb); br_clear(&neg1); br_clear(&one);
}

/* ============================================================================
 * 2. Exact-Q Bazley-Fox + Machin pi + Taylor sin + Gershgorin + Newton-Schulz
 * ============================================================================ */

typedef struct {
    BigRat lo, hi;
} Iv;

static void iv_init(Iv *x) { br_init(&x->lo); br_init(&x->hi); }
static void iv_clear(Iv *x) { br_clear(&x->lo); br_clear(&x->hi); }
static void iv_copy(Iv *dst, const Iv *src) { br_copy(&dst->lo, &src->lo); br_copy(&dst->hi, &src->hi); }

static void iv_add(Iv *out, const Iv *a, const Iv *b) {
    BigRat lo, hi;
    br_init(&lo); br_init(&hi);
    br_add(&lo, &a->lo, &b->lo);
    br_add(&hi, &a->hi, &b->hi);
    br_copy(&out->lo, &lo);
    br_copy(&out->hi, &hi);
    br_clear(&lo); br_clear(&hi);
}

static void iv_sub(Iv *out, const Iv *a, const Iv *b) {
    BigRat lo, hi;
    br_init(&lo); br_init(&hi);
    br_sub(&lo, &a->lo, &b->hi);
    br_sub(&hi, &a->hi, &b->lo);
    br_copy(&out->lo, &lo);
    br_copy(&out->hi, &hi);
    br_clear(&lo); br_clear(&hi);
}

static void iv_scale(Iv *out, const BigRat *c, const Iv *a) {
    BigRat p1, p2;
    br_init(&p1); br_init(&p2);
    br_mul(&p1, c, &a->lo);
    br_mul(&p2, c, &a->hi);
    if (c->num.sign >= 0) {
        br_copy(&out->lo, &p1);
        br_copy(&out->hi, &p2);
    } else {
        br_copy(&out->lo, &p2);
        br_copy(&out->hi, &p1);
    }
    br_clear(&p1); br_clear(&p2);
}

static void iv_mul(Iv *out, const Iv *a, const Iv *b) {
    BigRat ps[4];
    for (int i = 0; i < 4; i++) br_init(&ps[i]);
    br_mul(&ps[0], &a->lo, &b->lo);
    br_mul(&ps[1], &a->lo, &b->hi);
    br_mul(&ps[2], &a->hi, &b->lo);
    br_mul(&ps[3], &a->hi, &b->hi);
    int mn = 0, mx = 0;
    for (int i = 1; i < 4; i++) {
        if (br_cmp(&ps[i], &ps[mn]) < 0) mn = i;
        if (br_cmp(&ps[i], &ps[mx]) > 0) mx = i;
    }
    br_copy(&out->lo, &ps[mn]);
    br_copy(&out->hi, &ps[mx]);
    for (int i = 0; i < 4; i++) br_clear(&ps[i]);
}

static void atan_interval(Iv *out, int64_t inv_q, int n_terms) {
    BigRat inv_q2, s, term, t, div, rem;
    br_init(&inv_q2); br_init(&s); br_init(&term);
    br_init(&t); br_init(&div); br_init(&rem);
    br_set_i64(&inv_q2, 1, inv_q * inv_q);
    br_set_zero(&s);
    br_set_i64(&term, 1, inv_q);
    for (int k = 0; k < n_terms; k++) {
        br_set_i64(&div, 2 * k + 1, 1);
        br_div(&t, &term, &div);
        if (k % 2 == 0) br_add(&s, &s, &t);
        else br_sub(&s, &s, &t);
        br_mul(&term, &term, &inv_q2);
    }
    br_set_i64(&div, 2 * n_terms + 1, 1);
    br_div(&rem, &term, &div);
    if (n_terms % 2 == 0) {
        br_copy(&out->lo, &s);
        br_add(&out->hi, &s, &rem);
    } else {
        br_sub(&out->lo, &s, &rem);
        br_copy(&out->hi, &s);
    }
    br_clear(&inv_q2); br_clear(&s); br_clear(&term);
    br_clear(&t); br_clear(&div); br_clear(&rem);
}

static void machin_pi_interval(Iv *out) {
    Iv a, b;
    iv_init(&a); iv_init(&b);
    atan_interval(&a, 5, 12);
    atan_interval(&b, 239, 5);
    BigRat t1, t2;
    br_init(&t1); br_init(&t2);
    br_mul_i64(&t1, &a.lo, 16);
    br_mul_i64(&t2, &b.hi, 4);
    br_sub(&out->lo, &t1, &t2);
    br_mul_i64(&t1, &a.hi, 16);
    br_mul_i64(&t2, &b.lo, 4);
    br_sub(&out->hi, &t1, &t2);
    br_clear(&t1); br_clear(&t2);
    iv_clear(&a); iv_clear(&b);
}

static void sin_eval_pt(Iv *out, const BigRat *th, int n_terms) {
    BigRat s, p, th2, t, fact_r, rem;
    BigInt fact;
    br_init(&s); br_init(&p); br_init(&th2); br_init(&t); br_init(&fact_r); br_init(&rem);
    bi_init(&fact);
    br_set_zero(&s);
    br_copy(&p, th);
    br_mul(&th2, th, th);
    bi_set_u64(&fact, 1);
    for (int k = 0; k < n_terms; k++) {
        bi_copy(&fact_r.num, &fact);
        bi_set_u64(&fact_r.den, 1);
        br_div(&t, &p, &fact_r);
        if (k % 2 == 0) br_add(&s, &s, &t);
        else br_sub(&s, &s, &t);
        br_mul(&p, &p, &th2);
        bi_mul_u32(&fact, &fact, (uint32_t)((2 * k + 2) * (2 * k + 3)));
    }
    bi_copy(&fact_r.num, &fact);
    bi_set_u64(&fact_r.den, 1);
    br_div(&rem, &p, &fact_r);
    if (n_terms % 2 == 0) {
        br_copy(&out->lo, &s);
        br_add(&out->hi, &s, &rem);
    } else {
        br_sub(&out->lo, &s, &rem);
        br_copy(&out->hi, &s);
    }
    br_clear(&s); br_clear(&p); br_clear(&th2); br_clear(&t); br_clear(&fact_r); br_clear(&rem);
    bi_clear(&fact);
}

static Iv *build_sin_table(int M, const BigRat *pi_lo, const BigRat *pi_hi) {
    int half = M / 2;
    Iv *base = (Iv *)xmalloc((size_t)(half + 1) * sizeof(Iv));
    for (int i = 0; i <= half; i++) iv_init(&base[i]);
    br_set_i64(&base[half].lo, 1, 1);
    br_set_i64(&base[half].hi, 1, 1);
    BigRat r_over_M, th_lo, th_hi;
    br_init(&r_over_M); br_init(&th_lo); br_init(&th_hi);
    Iv ev_lo, ev_hi;
    iv_init(&ev_lo); iv_init(&ev_hi);
    for (int r = 1; r < half; r++) {
        br_set_i64(&r_over_M, r, M);
        br_mul(&th_lo, &r_over_M, pi_lo);
        br_mul(&th_hi, &r_over_M, pi_hi);
        sin_eval_pt(&ev_lo, &th_lo, 10);
        sin_eval_pt(&ev_hi, &th_hi, 10);
        br_floor_dyadic(&base[r].lo, &ev_lo.lo, 34);
        br_ceil_dyadic(&base[r].hi, &ev_hi.hi, 34);
    }
    br_clear(&r_over_M); br_clear(&th_lo); br_clear(&th_hi);
    iv_clear(&ev_lo); iv_clear(&ev_hi);

    Iv *tbl = (Iv *)xmalloc((size_t)(2 * M) * sizeof(Iv));
    for (int r = 0; r < 2 * M; r++) {
        iv_init(&tbl[r]);
        if (r <= half) iv_copy(&tbl[r], &base[r]);
        else if (r <= M) iv_copy(&tbl[r], &base[M - r]);
        else if (r <= M + half) {
            br_copy(&tbl[r].lo, &base[r - M].hi); br_neg(&tbl[r].lo);
            br_copy(&tbl[r].hi, &base[r - M].lo); br_neg(&tbl[r].hi);
        } else {
            br_copy(&tbl[r].lo, &base[2 * M - r].hi); br_neg(&tbl[r].lo);
            br_copy(&tbl[r].hi, &base[2 * M - r].lo); br_neg(&tbl[r].hi);
        }
    }
    for (int i = 0; i <= half; i++) iv_clear(&base[i]);
    free(base);
    return tbl;
}

static Iv *build_cos_cell_table(const BigRat *L, int M, int K_max, const BigRat *pi_lo, const BigRat *pi_hi, const Iv *sin_tbl) {
    Iv inv_pi;
    iv_init(&inv_pi);
    BigRat one, h, lk, k_r;
    br_init(&one); br_init(&h); br_init(&lk); br_init(&k_r);
    br_set_i64(&one, 1, 1);
    br_div(&inv_pi.lo, &one, pi_hi);
    br_div(&inv_pi.hi, &one, pi_lo);
    br_set_i64(&k_r, M, 1);
    br_div(&h, L, &k_r);

    Iv *I1 = (Iv *)xmalloc((size_t)((K_max + 1) * M) * sizeof(Iv));
    for (int idx = 0; idx < (K_max + 1) * M; idx++) iv_init(&I1[idx]);
    for (int i = 0; i < M; i++) {
        br_copy(&I1[i].lo, &h);
        br_copy(&I1[i].hi, &h);
    }
    Iv coeff, diff;
    iv_init(&coeff); iv_init(&diff);
    for (int k = 1; k <= K_max; k++) {
        br_set_i64(&k_r, k, 1);
        br_div(&lk, L, &k_r);
        iv_scale(&coeff, &lk, &inv_pi);
        for (int i = 0; i < M; i++) {
            int i1 = (k * (i + 1)) % (2 * M);
            int i0 = (k * i) % (2 * M);
            iv_sub(&diff, &sin_tbl[i1], &sin_tbl[i0]);
            iv_mul(&I1[k * M + i], &coeff, &diff);
        }
    }
    iv_clear(&inv_pi); iv_clear(&coeff); iv_clear(&diff);
    br_clear(&one); br_clear(&h); br_clear(&lk); br_clear(&k_r);
    return I1;
}

static void dw_cell_min(BigRat *out, const BigRat *x0, const BigRat *x1, const BigRat *a_q) {
    if (br_cmp(x0, a_q) <= 0 && br_cmp(a_q, x1) <= 0) {
        br_set_zero(out);
        return;
    }
    BigRat a2, x02, x12, d0, d1, v0, v1;
    br_init(&a2); br_init(&x02); br_init(&x12);
    br_init(&d0); br_init(&d1); br_init(&v0); br_init(&v1);
    br_mul(&a2, a_q, a_q);
    br_mul(&x02, x0, x0);
    br_mul(&x12, x1, x1);
    br_sub(&d0, &x02, &a2); br_mul(&v0, &d0, &d0);
    br_sub(&d1, &x12, &a2); br_mul(&v1, &d1, &d1);
    br_copy(out, (br_cmp(&v0, &v1) < 0) ? &v0 : &v1);
    br_clear(&a2); br_clear(&x02); br_clear(&x12);
    br_clear(&d0); br_clear(&d1); br_clear(&v0); br_clear(&v1);
}

static void verify_bf_cert(
    const JsonVal *cert, const char *exp_kind, int exp_r_def,
    const Iv *pi_m, const BigRat *exp_a, const BigRat *strip_mu,
    BigRat *mu_out
) {
    const char *kind = j_str(j_get(cert, "kind"));
    if (strcmp(kind, exp_kind) != 0) die("BF kind mismatch");
    BigRat a_q, L_q, eps_q, mu_q, pi_lo, pi_hi;
    br_init(&a_q); br_init(&L_q); br_init(&eps_q); br_init(&mu_q);
    br_init(&pi_lo); br_init(&pi_hi);
    br_parse(&a_q, j_str(j_get(cert, "a")));
    if (exp_a && !br_eq(&a_q, exp_a)) die("BF barrier a mismatch");
    br_parse(&L_q, j_str(j_get(cert, "L")));
    int M = (int)j_i64(j_get(cert, "M"));
    int K = (int)j_i64(j_get(cert, "K"));
    br_parse(&eps_q, j_str(j_get(cert, "eps")));
    br_parse(&mu_q, j_str(j_get(cert, "mu")));
    int r_def = (int)j_i64(j_get(cert, "r_deflate"));
    if (r_def != exp_r_def) die("BF r_deflate mismatch");
    if (L_q.num.sign <= 0 || eps_q.num.sign <= 0 || M < 4 || M % 2 != 0 || K < 1)
        die("BF invalid domain parameters");

    br_parse(&pi_lo, j_str(j_get(cert, "pi_lo")));
    br_parse(&pi_hi, j_str(j_get(cert, "pi_hi")));
    if (pi_lo.num.sign <= 0 || br_cmp(&pi_lo, &pi_m->lo) > 0 || br_cmp(&pi_hi, &pi_m->hi) < 0)
        die("BF pi interval does not enclose Machin pi");

    Iv *sin_tbl = build_sin_table(M, &pi_lo, &pi_hi);
    int K_max = 2 * K + 2;
    Iv *I1 = build_cos_cell_table(&L_q, M, K_max, &pi_lo, &pi_hi, sin_tbl);

    BigRat h, M_r, half_r, one_r, pi_over_L_sq, L2;
    br_init(&h); br_init(&M_r); br_init(&half_r); br_init(&one_r);
    br_init(&pi_over_L_sq); br_init(&L2);
    br_set_i64(&M_r, M, 1);
    br_div(&h, &L_q, &M_r);
    br_set_i64(&half_r, 1, 2);
    br_set_i64(&one_r, 1, 1);
    br_mul(&L2, &L_q, &L_q);
    {
        BigRat p2;
        br_init(&p2);
        br_mul(&p2, &pi_lo, &pi_lo);
        br_div(&pi_over_L_sq, &p2, &L2);
        br_clear(&p2);
    }

    int d = 0;
    BigRat *G_mid = NULL, *G_rad = NULL, *W_diag = NULL, *Lam_lo = NULL;
    BigRat tail_lo;
    br_init(&tail_lo);

    bool is_1d = (strcmp(kind, "dw_even") == 0 || strcmp(kind, "dw_odd") == 0 || strcmp(kind, "ym_strip") == 0);
    if (is_1d) {
        bool is_odd = (strcmp(kind, "dw_odd") == 0);
        bool is_strip = (strcmp(kind, "ym_strip") == 0);
        d = K;
        G_mid = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
        G_rad = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
        W_diag = (BigRat *)xmalloc((size_t)d * sizeof(BigRat));
        Lam_lo = (BigRat *)xmalloc((size_t)d * sizeof(BigRat));
        for (int i = 0; i < d * d; i++) { br_init(&G_mid[i]); br_init(&G_rad[i]); }
        for (int i = 0; i < d; i++) { br_init(&W_diag[i]); br_init(&Lam_lo[i]); }

        BigRat *inv_v = (BigRat *)xmalloc((size_t)M * sizeof(BigRat));
        for (int i = 0; i < M; i++) {
            br_init(&inv_v[i]);
            BigRat x0, x1, vmin, denom;
            br_init(&x0); br_init(&x1); br_init(&vmin); br_init(&denom);
            br_mul_i64(&x0, &h, i);
            br_mul_i64(&x1, &h, i + 1);
            if (is_strip) {
                BigRat x02;
                br_init(&x02);
                br_mul(&x02, &x0, &x0);
                br_mul(&vmin, &L2, &x02);
                br_clear(&x02);
            } else {
                dw_cell_min(&vmin, &x0, &x1, &a_q);
            }
            br_add(&denom, &vmin, &eps_q);
            br_div(&inv_v[i], &one_r, &denom);
            br_clear(&x0); br_clear(&x1); br_clear(&vmin); br_clear(&denom);
        }

        Iv acc, comb, cab, scaled;
        iv_init(&acc); iv_init(&comb); iv_init(&cab); iv_init(&scaled);
        BigRat mid, rad, sum_lh, diff_lh;
        br_init(&mid); br_init(&rad); br_init(&sum_lh); br_init(&diff_lh);
        for (int m1 = 0; m1 < d; m1++) {
            for (int m2 = m1; m2 < d; m2++) {
                br_set_zero(&acc.lo); br_set_zero(&acc.hi);
                int kdiff = (m1 >= m2) ? (m1 - m2) : (m2 - m1);
                int ksum = is_odd ? (m1 + m2 + 1) : (m1 + m2);
                for (int i = 0; i < M; i++) {
                    if (is_odd) iv_sub(&comb, &I1[kdiff * M + i], &I1[ksum * M + i]);
                    else iv_add(&comb, &I1[kdiff * M + i], &I1[ksum * M + i]);
                    iv_scale(&cab, &half_r, &comb);
                    iv_scale(&scaled, &inv_v[i], &cab);
                    iv_add(&acc, &acc, &scaled);
                }
                br_add(&sum_lh, &acc.lo, &acc.hi);
                br_mul(&mid, &sum_lh, &half_r);
                br_sub(&diff_lh, &acc.hi, &acc.lo);
                br_mul(&rad, &diff_lh, &half_r);
                br_copy(&G_mid[m1 * d + m2], &mid);
                br_copy(&G_mid[m2 * d + m1], &mid);
                br_copy(&G_rad[m1 * d + m2], &rad);
                br_copy(&G_rad[m2 * d + m1], &rad);
            }
        }
        iv_clear(&acc); iv_clear(&comb); iv_clear(&cab); iv_clear(&scaled);
        br_clear(&mid); br_clear(&rad); br_clear(&sum_lh); br_clear(&diff_lh);
        for (int i = 0; i < M; i++) br_clear(&inv_v[i]);
        free(inv_v);

        if (is_odd) {
            BigRat halfL, fac, f2, prod;
            br_init(&halfL); br_init(&fac); br_init(&f2); br_init(&prod);
            br_mul(&halfL, &L_q, &half_r);
            for (int m = 0; m < d; m++) {
                br_copy(&W_diag[m], &halfL);
                br_set_i64(&fac, 2 * m + 1, 2);
                br_mul(&f2, &fac, &fac);
                br_mul(&prod, &pi_over_L_sq, &f2);
                br_sub(&Lam_lo[m], &prod, &eps_q);
            }
            br_set_i64(&fac, 2 * K + 1, 2);
            br_mul(&f2, &fac, &fac);
            br_mul(&prod, &pi_over_L_sq, &f2);
            br_sub(&tail_lo, &prod, &eps_q);
            br_clear(&halfL); br_clear(&fac); br_clear(&f2); br_clear(&prod);
        } else {
            BigRat halfL, prod;
            br_init(&halfL); br_init(&prod);
            br_mul(&halfL, &L_q, &half_r);
            for (int m = 0; m < d; m++) {
                br_copy(&W_diag[m], (m == 0) ? &L_q : &halfL);
                br_mul_i64(&prod, &pi_over_L_sq, (int64_t)m * m);
                br_sub(&Lam_lo[m], &prod, &eps_q);
            }
            br_mul_i64(&prod, &pi_over_L_sq, (int64_t)K * K);
            br_sub(&tail_lo, &prod, &eps_q);
            br_clear(&halfL); br_clear(&prod);
        }
        if (!is_strip) {
            BigRat a2, diff, bval;
            br_init(&a2); br_init(&diff); br_init(&bval);
            br_mul(&a2, &a_q, &a_q);
            br_sub(&diff, &L2, &a2);
            br_mul(&bval, &diff, &diff);
            if (br_cmp(&L_q, &a_q) <= 0 || br_cmp(&bval, &mu_q) <= 0)
                die("BF DW outer barrier cutoff failed");
            br_clear(&a2); br_clear(&diff); br_clear(&bval);
        }
    } else if (strcmp(kind, "ym_2d_A1") == 0) {
        if (!strip_mu || br_cmp(strip_mu, &mu_q) < 0) die("BF ym_2d_A1 strip bound < mu");
        BigRat L4;
        br_init(&L4);
        br_mul(&L4, &L2, &L2);
        if (br_cmp(&L4, &mu_q) <= 0) die("BF ym_2d_A1 outer corner L^4 <= mu");
        br_clear(&L4);

        int max_b = (K + 1) * (K + 1);
        int *bm = (int *)xmalloc((size_t)max_b * sizeof(int));
        int *bn = (int *)xmalloc((size_t)max_b * sizeof(int));
        d = 0;
        for (int m = 0; m <= K; m++) {
            for (int n = m; n <= K; n++) {
                if (m * m + n * n <= K * K) {
                    bm[d] = m; bn[d] = n; d++;
                }
            }
        }
        G_mid = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
        G_rad = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
        W_diag = (BigRat *)xmalloc((size_t)d * sizeof(BigRat));
        Lam_lo = (BigRat *)xmalloc((size_t)d * sizeof(BigRat));
        for (int i = 0; i < d * d; i++) { br_init(&G_mid[i]); br_init(&G_rad[i]); }
        for (int i = 0; i < d; i++) { br_init(&W_diag[i]); br_init(&Lam_lo[i]); }

        BigRat *w1 = (BigRat *)xmalloc((size_t)(K + 1) * sizeof(BigRat));
        for (int m = 0; m <= K; m++) {
            br_init(&w1[m]);
            if (m == 0) br_copy(&w1[m], &L_q);
            else br_mul(&w1[m], &L_q, &half_r);
        }
        for (int a = 0; a < d; a++) {
            br_mul(&W_diag[a], &w1[bm[a]], &w1[bn[a]]);
            if (bm[a] != bn[a]) br_mul_i64(&W_diag[a], &W_diag[a], 2);
            BigRat prod;
            br_init(&prod);
            br_mul_i64(&prod, &pi_over_L_sq, (int64_t)(bm[a] * bm[a] + bn[a] * bn[a]));
            br_sub(&Lam_lo[a], &prod, &eps_q);
            br_clear(&prod);
        }
        {
            BigRat prod;
            br_init(&prod);
            br_mul_i64(&prod, &pi_over_L_sq, (int64_t)(K * K + 1));
            br_sub(&tail_lo, &prod, &eps_q);
            br_clear(&prod);
        }
        for (int m = 0; m <= K; m++) br_clear(&w1[m]);
        free(w1);

        int Kp = K + 1;
        size_t jsz = (size_t)Kp * (size_t)Kp * (size_t)M;
        BigRat *J_mid = (BigRat *)xmalloc(jsz * sizeof(BigRat));
        BigRat *J_rad = (BigRat *)xmalloc(jsz * sizeof(BigRat));
        for (size_t i = 0; i < jsz; i++) { br_init(&J_mid[i]); br_init(&J_rad[i]); }

        Iv comb, cab;
        iv_init(&comb); iv_init(&cab);
        BigRat sum_lh, diff_lh, mid, rad, mid_r, err, aerr;
        br_init(&sum_lh); br_init(&diff_lh); br_init(&mid); br_init(&rad);
        br_init(&mid_r); br_init(&err); br_init(&aerr);
        for (int m1 = 0; m1 <= K; m1++) {
            for (int m2 = 0; m2 <= K; m2++) {
                int kdiff = (m1 >= m2) ? (m1 - m2) : (m2 - m1);
                int ksum = m1 + m2;
                for (int i = 0; i < M; i++) {
                    iv_add(&comb, &I1[kdiff * M + i], &I1[ksum * M + i]);
                    iv_scale(&cab, &half_r, &comb);
                    br_add(&sum_lh, &cab.lo, &cab.hi);
                    br_mul(&mid, &sum_lh, &half_r);
                    br_sub(&diff_lh, &cab.hi, &cab.lo);
                    br_mul(&rad, &diff_lh, &half_r);
                    br_nearest_dyadic(&mid_r, &mid, 34);
                    br_sub(&err, &mid, &mid_r);
                    br_abs(&aerr, &err);
                    size_t idx = ((size_t)m1 * (size_t)Kp + (size_t)m2) * (size_t)M + (size_t)i;
                    br_copy(&J_mid[idx], &mid_r);
                    br_add(&J_rad[idx], &rad, &aerr);
                }
            }
        }
        iv_clear(&comb); iv_clear(&cab);
        br_clear(&sum_lh); br_clear(&diff_lh); br_clear(&mid); br_clear(&rad);
        br_clear(&mid_r); br_clear(&err); br_clear(&aerr);

        BigRat *inv_v = (BigRat *)xmalloc((size_t)(M * M) * sizeof(BigRat));
        for (int i = 0; i < M; i++) {
            BigRat xi, xi2;
            br_init(&xi); br_init(&xi2);
            br_mul_i64(&xi, &h, i);
            br_mul(&xi2, &xi, &xi);
            for (int j = 0; j < M; j++) {
                br_init(&inv_v[i * M + j]);
                BigRat yj, yj2, v, den;
                br_init(&yj); br_init(&yj2); br_init(&v); br_init(&den);
                br_mul_i64(&yj, &h, j);
                br_mul(&yj2, &yj, &yj);
                br_mul(&v, &xi2, &yj2);
                br_add(&den, &v, &eps_q);
                br_div(&inv_v[i * M + j], &one_r, &den);
                br_clear(&yj); br_clear(&yj2); br_clear(&v); br_clear(&den);
            }
            br_clear(&xi); br_clear(&xi2);
        }

        BigRat *P_mid = (BigRat *)xmalloc(jsz * sizeof(BigRat));
        BigRat *P_rad = (BigRat *)xmalloc(jsz * sizeof(BigRat));
        for (size_t i = 0; i < jsz; i++) { br_init(&P_mid[i]); br_init(&P_rad[i]); }
        BigRat t1, t2;
        br_init(&t1); br_init(&t2);
        for (int p1 = 0; p1 <= K; p1++) {
            for (int p2 = p1; p2 <= K; p2++) {
                for (int j = 0; j < M; j++) {
                    size_t pidx = ((size_t)p1 * (size_t)Kp + (size_t)p2) * (size_t)M + (size_t)j;
                    size_t pidx2 = ((size_t)p2 * (size_t)Kp + (size_t)p1) * (size_t)M + (size_t)j;
                    for (int i = 0; i < M; i++) {
                        size_t jidx = ((size_t)p1 * (size_t)Kp + (size_t)p2) * (size_t)M + (size_t)i;
                        const BigRat *w = &inv_v[i * M + j];
                        br_mul(&t1, w, &J_mid[jidx]);
                        br_add(&P_mid[pidx], &P_mid[pidx], &t1);
                        br_mul(&t2, w, &J_rad[jidx]);
                        br_add(&P_rad[pidx], &P_rad[pidx], &t2);
                    }
                    if (p1 != p2) {
                        br_copy(&P_mid[pidx2], &P_mid[pidx]);
                        br_copy(&P_rad[pidx2], &P_rad[pidx]);
                    }
                }
            }
        }
        for (int i = 0; i < M * M; i++) br_clear(&inv_v[i]);
        free(inv_v);

        BigRat am1, am2, t3;
        br_init(&am1); br_init(&am2); br_init(&t3);
        for (int a = 0; a < d; a++) {
            int ta[2][2] = {{bm[a], bn[a]}, {bn[a], bm[a]}};
            int nta = (bm[a] == bn[a]) ? 1 : 2;
            for (int b = a; b < d; b++) {
                int tb[2][2] = {{bm[b], bn[b]}, {bn[b], bm[b]}};
                int ntb = (bm[b] == bn[b]) ? 1 : 2;
                BigRat sm, sr;
                br_init(&sm); br_init(&sr);
                for (int ia = 0; ia < nta; ia++) {
                    int p1 = ta[ia][0], q1 = ta[ia][1];
                    for (int ib = 0; ib < ntb; ib++) {
                        int p2 = tb[ib][0], q2 = tb[ib][1];
                        for (int j = 0; j < M; j++) {
                            size_t pidx = ((size_t)p1 * (size_t)Kp + (size_t)p2) * (size_t)M + (size_t)j;
                            size_t jidx = ((size_t)q1 * (size_t)Kp + (size_t)q2) * (size_t)M + (size_t)j;
                            const BigRat *m1v = &P_mid[pidx], *r1v = &P_rad[pidx];
                            const BigRat *m2v = &J_mid[jidx], *r2v = &J_rad[jidx];
                            br_mul(&t1, m1v, m2v);
                            br_add(&sm, &sm, &t1);
                            br_abs(&am1, m1v); br_abs(&am2, m2v);
                            br_mul(&t1, &am1, r2v);
                            br_mul(&t2, &am2, r1v);
                            br_mul(&t3, r1v, r2v);
                            br_add(&sr, &sr, &t1);
                            br_add(&sr, &sr, &t2);
                            br_add(&sr, &sr, &t3);
                        }
                    }
                }
                br_copy(&G_mid[a * d + b], &sm);
                br_copy(&G_mid[b * d + a], &sm);
                br_copy(&G_rad[a * d + b], &sr);
                br_copy(&G_rad[b * d + a], &sr);
                br_clear(&sm); br_clear(&sr);
            }
        }
        br_clear(&t1); br_clear(&t2); br_clear(&t3); br_clear(&am1); br_clear(&am2);
        for (size_t i = 0; i < jsz; i++) {
            br_clear(&J_mid[i]); br_clear(&J_rad[i]);
            br_clear(&P_mid[i]); br_clear(&P_rad[i]);
        }
        free(J_mid); free(J_rad); free(P_mid); free(P_rad);
        free(bm); free(bn);
    } else {
        die("Unknown BF kind");
    }

    if (br_cmp(&tail_lo, &mu_q) <= 0) die("BF cosine tail cutoff failed");

    const JsonVal *jGup = j_get(cert, "G_up");
    const JsonVal *jKq = j_get(cert, "K_q");
    if (jGup->type != J_ARR || (int)jGup->len != d || jKq->type != J_ARR || (int)jKq->len != d)
        die("BF G_up/K_q size mismatch");

    BigRat *G_up = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
    BigRat *K_q = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
    for (int i = 0; i < d; i++) {
        if (jGup->items[i]->type != J_ARR || (int)jGup->items[i]->len != d) die("BF G_up row size mismatch");
        if (jKq->items[i]->type != J_ARR || (int)jKq->items[i]->len != d) die("BF K_q row size mismatch");
        for (int j = 0; j < d; j++) {
            br_init(&G_up[i * d + j]);
            br_init(&K_q[i * d + j]);
            br_parse(&G_up[i * d + j], j_str(jGup->items[i]->items[j]));
            br_parse(&K_q[i * d + j], j_str(jKq->items[i]->items[j]));
        }
    }
    for (int i = 0; i < d; i++) {
        for (int j = i + 1; j < d; j++) {
            if (!br_eq(&G_up[i * d + j], &G_up[j * d + i])) die("BF asymmetric G_up");
            if (!br_eq(&K_q[i * d + j], &K_q[j * d + i])) die("BF asymmetric K_q");
        }
    }

    /* Exact Gershgorin diagonal-dominance proof that G_up >= G_exact */
    BigRat diag_m, req, diff, adiff;
    br_init(&diag_m); br_init(&req); br_init(&diff); br_init(&adiff);
    for (int a = 0; a < d; a++) {
        br_sub(&diag_m, &G_up[a * d + a], &G_mid[a * d + a]);
        br_copy(&req, &G_rad[a * d + a]);
        for (int b = 0; b < d; b++) {
            if (b != a) {
                br_add(&req, &req, &G_rad[a * d + b]);
                br_sub(&diff, &G_up[a * d + b], &G_mid[a * d + b]);
                br_abs(&adiff, &diff);
                br_add(&req, &req, &adiff);
            }
        }
        if (br_cmp(&diag_m, &req) < 0) die("BF Gershgorin upper bound failed");
    }
    br_clear(&diag_m); br_clear(&req); br_clear(&diff); br_clear(&adiff);

    if (!graded_bareiss_is_pd(d, G_up, NULL)) die("BF G_up failed exact PD check");

    BigRat *KG = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
    BigRat *KGK = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
    BigRat *H_def = (BigRat *)xmalloc((size_t)(d * d) * sizeof(BigRat));
    for (int i = 0; i < d * d; i++) {
        br_init(&KG[i]); br_init(&KGK[i]); br_init(&H_def[i]);
    }
    mat_mul_br(d, d, d, KG, K_q, G_up);
    mat_mul_br(d, d, d, KGK, KG, K_q);

    BigRat twoK, Yij, ww, t1;
    br_init(&twoK); br_init(&Yij); br_init(&ww); br_init(&t1);
    for (int i = 0; i < d; i++) {
        for (int j = 0; j < d; j++) {
            br_mul_i64(&twoK, &K_q[i * d + j], 2);
            br_sub(&Yij, &twoK, &KGK[i * d + j]);
            br_mul(&ww, &W_diag[i], &W_diag[j]);
            br_mul(&H_def[i * d + j], &ww, &Yij);
        }
        br_sub(&t1, &Lam_lo[i], &mu_q);
        br_mul(&ww, &W_diag[i], &t1);
        br_add(&H_def[i * d + i], &H_def[i * d + i], &ww);
    }

    const JsonVal *deflators = j_get(cert, "deflators");
    if (deflators->type != J_ARR || (int)deflators->len > r_def) die("BF too many deflators");
    BigRat c_q, cu, prod;
    br_init(&c_q); br_init(&cu); br_init(&prod);
    BigRat *u_q = (BigRat *)xmalloc((size_t)d * sizeof(BigRat));
    for (int i = 0; i < d; i++) br_init(&u_q[i]);
    for (size_t di = 0; di < deflators->len; di++) {
        const JsonVal *df = deflators->items[di];
        br_parse(&c_q, j_str(j_get(df, "c")));
        if (c_q.num.sign <= 0) die("BF non-positive deflation scalar");
        const JsonVal *ju = j_get(df, "u");
        if (ju->type != J_ARR || (int)ju->len != d) die("BF deflator dimension mismatch");
        for (int p = 0; p < d; p++) br_parse(&u_q[p], j_str(ju->items[p]));
        for (int p = 0; p < d; p++) {
            br_mul(&cu, &c_q, &u_q[p]);
            for (int q = 0; q < d; q++) {
                br_mul(&prod, &cu, &u_q[q]);
                br_add(&H_def[p * d + q], &H_def[p * d + q], &prod);
            }
        }
    }
    if (!graded_bareiss_is_pd(d, H_def, NULL)) die("BF deflated matrix failed exact PD check");

    br_copy(mu_out, &mu_q);

    for (int i = 0; i < d; i++) br_clear(&u_q[i]);
    free(u_q);
    br_clear(&c_q); br_clear(&cu); br_clear(&prod);
    br_clear(&twoK); br_clear(&Yij); br_clear(&ww); br_clear(&t1);
    for (int i = 0; i < d * d; i++) {
        br_clear(&G_mid[i]); br_clear(&G_rad[i]); br_clear(&G_up[i]); br_clear(&K_q[i]);
        br_clear(&KG[i]); br_clear(&KGK[i]); br_clear(&H_def[i]);
    }
    for (int i = 0; i < d; i++) { br_clear(&W_diag[i]); br_clear(&Lam_lo[i]); }
    free(G_mid); free(G_rad); free(W_diag); free(Lam_lo);
    free(G_up); free(K_q); free(KG); free(KGK); free(H_def);
    for (int i = 0; i < 2 * M; i++) iv_clear(&sin_tbl[i]);
    free(sin_tbl);
    for (int i = 0; i < (K_max + 1) * M; i++) iv_clear(&I1[i]);
    free(I1);
    br_clear(&a_q); br_clear(&L_q); br_clear(&eps_q); br_clear(&mu_q);
    br_clear(&pi_lo); br_clear(&pi_hi);
    br_clear(&h); br_clear(&M_r); br_clear(&half_r); br_clear(&one_r);
    br_clear(&pi_over_L_sq); br_clear(&L2); br_clear(&tail_lo);
}

/* ============================================================================
 * 3. Exact 2D and 1D Unnormalized Hermite Variational & Temple-Kato Engine
 * ============================================================================ */

typedef struct {
    int m, n;
    BigRat v;
} HTerm2;

typedef struct {
    HTerm2 *t;
    size_t n, cap;
} HVec2;

static void hv2_init(HVec2 *v) { v->t = NULL; v->n = 0; v->cap = 0; }
static void hv2_clear(HVec2 *v) {
    for (size_t i = 0; i < v->n; i++) br_clear(&v->t[i].v);
    free(v->t); v->t = NULL; v->n = 0; v->cap = 0;
}

static int cmp_mn(int m1, int n1, int m2, int n2) {
    if (m1 != m2) return (m1 < m2) ? -1 : 1;
    if (n1 != n2) return (n1 < n2) ? -1 : 1;
    return 0;
}

static void hv2_add(HVec2 *hv, int m, int n, const BigRat *val) {
    if (br_is_zero(val)) return;
    size_t lo = 0, hi = hv->n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int c = cmp_mn(hv->t[mid].m, hv->t[mid].n, m, n);
        if (c == 0) {
            br_add(&hv->t[mid].v, &hv->t[mid].v, val);
            if (br_is_zero(&hv->t[mid].v)) {
                br_clear(&hv->t[mid].v);
                memmove(&hv->t[mid], &hv->t[mid + 1], (hv->n - mid - 1) * sizeof(HTerm2));
                hv->n--;
            }
            return;
        }
        if (c < 0) lo = mid + 1;
        else hi = mid;
    }
    if (hv->n == hv->cap) {
        hv->cap = hv->cap ? hv->cap * 2 : 16;
        hv->t = (HTerm2 *)xrealloc(hv->t, hv->cap * sizeof(HTerm2));
    }
    memmove(&hv->t[lo + 1], &hv->t[lo], (hv->n - lo) * sizeof(HTerm2));
    hv->t[lo].m = m; hv->t[lo].n = n;
    br_init(&hv->t[lo].v);
    br_copy(&hv->t[lo].v, val);
    hv->n++;
}

static const BigRat *hv2_find(const HVec2 *hv, int m, int n) {
    size_t lo = 0, hi = hv->n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int c = cmp_mn(hv->t[mid].m, hv->t[mid].n, m, n);
        if (c == 0) return &hv->t[mid].v;
        if (c < 0) lo = mid + 1;
        else hi = mid;
    }
    return NULL;
}

static void parse_herm_2d(HVec2 *out, const JsonVal *arr, int px, int py, int sym_mode, int *max_idx) {
    if (!arr || arr->type != J_ARR || arr->len == 0) die("Empty 2D Hermite vector");
    hv2_clear(out);
    BigInt man;
    BigRat val;
    bi_init(&man); br_init(&val);
    for (size_t i = 0; i < arr->len; i++) {
        const JsonVal *it = arr->items[i];
        if (it->type != J_ARR || it->len != 4) die("Invalid 2D Hermite entry");
        int m = (int)j_i64(it->items[0]);
        int n = (int)j_i64(it->items[1]);
        j_bi(&man, it->items[2]);
        int sh = (int)j_i64(it->items[3]);
        if (m < 0 || n < 0 || (m % 2) != px || (n % 2) != py) die("2D Hermite parity violation");
        if (hv2_find(out, m, n) != NULL) die("Duplicate 2D Hermite mode");
        br_set_dyadic(&val, &man, -sh);
        hv2_add(out, m, n, &val);
        if (m > *max_idx) *max_idx = m;
        if (n > *max_idx) *max_idx = n;
    }
    if (sym_mode != 0) {
        BigRat expected;
        br_init(&expected);
        for (size_t i = 0; i < out->n; i++) {
            int m = out->t[i].m, n = out->t[i].n;
            if (sym_mode == -1 && m == n && !br_is_zero(&out->t[i].v))
                die("Antisymmetric 2D Hermite diagonal nonzero");
            const BigRat *sw = hv2_find(out, n, m);
            br_mul_i64(&expected, &out->t[i].v, sym_mode);
            if (!sw || !br_eq(sw, &expected)) die("2D Hermite exchange symmetry violation");
        }
        br_clear(&expected);
    }
    bi_clear(&man); br_clear(&val);
}

static void apply_1d_herm2(HVec2 *out, const HVec2 *in, int axis, bool is_p2) {
    hv2_clear(out);
    int s = is_p2 ? -1 : 1;
    BigRat fac, prod;
    br_init(&fac); br_init(&prod);
    for (size_t i = 0; i < in->n; i++) {
        int m = in->t[i].m, n = in->t[i].n;
        int k = (axis == 0) ? m : n;
        int dks[3] = { 2, 0, -2 };
        int64_t fnum[3] = { s, 2 * k + 1, (int64_t)s * k * (k - 1) };
        int64_t fden[3] = { 4, 2, 1 };
        for (int t = 0; t < 3; t++) {
            int nk = k + dks[t];
            if (nk < 0 || fnum[t] == 0) continue;
            br_set_i64(&fac, fnum[t], fden[t]);
            br_mul(&prod, &in->t[i].v, &fac);
            hv2_add(out, (axis == 0) ? nk : m, (axis == 0) ? n : nk, &prod);
        }
    }
    br_clear(&fac); br_clear(&prod);
}

static void apply_ym_2d(HVec2 *out, const HVec2 *in) {
    HVec2 p1, p2, x1, xy;
    hv2_init(&p1); hv2_init(&p2); hv2_init(&x1); hv2_init(&xy);
    apply_1d_herm2(&p1, in, 0, true);
    apply_1d_herm2(&p2, in, 1, true);
    apply_1d_herm2(&x1, in, 0, false);
    apply_1d_herm2(&xy, &x1, 1, false);
    hv2_clear(out);
    for (size_t i = 0; i < p1.n; i++) hv2_add(out, p1.t[i].m, p1.t[i].n, &p1.t[i].v);
    for (size_t i = 0; i < p2.n; i++) hv2_add(out, p2.t[i].m, p2.t[i].n, &p2.t[i].v);
    for (size_t i = 0; i < xy.n; i++) hv2_add(out, xy.t[i].m, xy.t[i].n, &xy.t[i].v);
    hv2_clear(&p1); hv2_clear(&p2); hv2_clear(&x1); hv2_clear(&xy);
}

static void inner_2d_herm(BigRat *out, const HVec2 *d1, const HVec2 *d2, const BigInt *w1) {
    br_set_zero(out);
    BigRat w_r, prod, term;
    br_init(&w_r); br_init(&prod); br_init(&term);
    for (size_t i = 0; i < d1->n; i++) {
        const BigRat *v2 = hv2_find(d2, d1->t[i].m, d1->t[i].n);
        if (!v2) continue;
        bi_mul(&w_r.num, &w1[d1->t[i].m], &w1[d1->t[i].n]);
        bi_set_u64(&w_r.den, 1);
        br_mul(&prod, &d1->t[i].v, v2);
        br_mul(&term, &w_r, &prod);
        br_add(out, out, &term);
    }
    br_clear(&w_r); br_clear(&prod); br_clear(&term);
}

static void rayleigh_var_2d(const HVec2 *v, const BigInt *w1, HVec2 *Hv_out, BigRat *eta_out, BigRat *sig2_out) {
    apply_ym_2d(Hv_out, v);
    BigRat nrm, vHv, neg_eta, sv, rr;
    br_init(&nrm); br_init(&vHv); br_init(&neg_eta); br_init(&sv); br_init(&rr);
    inner_2d_herm(&nrm, v, v, w1);
    if (nrm.num.sign <= 0) die("Zero-norm 2D Hermite vector");
    inner_2d_herm(&vHv, v, Hv_out, w1);
    br_div(eta_out, &vHv, &nrm);

    HVec2 res;
    hv2_init(&res);
    br_copy(&neg_eta, eta_out); br_neg(&neg_eta);
    for (size_t i = 0; i < Hv_out->n; i++) hv2_add(&res, Hv_out->t[i].m, Hv_out->t[i].n, &Hv_out->t[i].v);
    for (size_t i = 0; i < v->n; i++) {
        br_mul(&sv, &neg_eta, &v->t[i].v);
        hv2_add(&res, v->t[i].m, v->t[i].n, &sv);
    }
    inner_2d_herm(&rr, &res, &res, w1);
    br_div(sig2_out, &rr, &nrm);
    hv2_clear(&res);
    br_clear(&nrm); br_clear(&vHv); br_clear(&neg_eta); br_clear(&sv); br_clear(&rr);
}

typedef struct {
    int n;
    BigRat v;
} HTerm1;

typedef struct {
    HTerm1 *t;
    size_t n, cap;
} HVec1;

static void hv1_init(HVec1 *v) { v->t = NULL; v->n = 0; v->cap = 0; }
static void hv1_clear(HVec1 *v) {
    for (size_t i = 0; i < v->n; i++) br_clear(&v->t[i].v);
    free(v->t); v->t = NULL; v->n = 0; v->cap = 0;
}

static void hv1_add(HVec1 *hv, int n, const BigRat *val) {
    if (br_is_zero(val)) return;
    size_t lo = 0, hi = hv->n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (hv->t[mid].n == n) {
            br_add(&hv->t[mid].v, &hv->t[mid].v, val);
            if (br_is_zero(&hv->t[mid].v)) {
                br_clear(&hv->t[mid].v);
                memmove(&hv->t[mid], &hv->t[mid + 1], (hv->n - mid - 1) * sizeof(HTerm1));
                hv->n--;
            }
            return;
        }
        if (hv->t[mid].n < n) lo = mid + 1;
        else hi = mid;
    }
    if (hv->n == hv->cap) {
        hv->cap = hv->cap ? hv->cap * 2 : 16;
        hv->t = (HTerm1 *)xrealloc(hv->t, hv->cap * sizeof(HTerm1));
    }
    memmove(&hv->t[lo + 1], &hv->t[lo], (hv->n - lo) * sizeof(HTerm1));
    hv->t[lo].n = n;
    br_init(&hv->t[lo].v);
    br_copy(&hv->t[lo].v, val);
    hv->n++;
}

static const BigRat *hv1_find(const HVec1 *hv, int n) {
    size_t lo = 0, hi = hv->n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (hv->t[mid].n == n) return &hv->t[mid].v;
        if (hv->t[mid].n < n) lo = mid + 1;
        else hi = mid;
    }
    return NULL;
}

static void parse_herm_1d(HVec1 *out, const JsonVal *arr, int parity, int *max_n) {
    if (!arr || arr->type != J_ARR || arr->len == 0) die("Empty 1D Hermite vector");
    hv1_clear(out);
    BigInt man;
    BigRat val;
    bi_init(&man); br_init(&val);
    for (size_t i = 0; i < arr->len; i++) {
        const JsonVal *it = arr->items[i];
        if (it->type != J_ARR || it->len != 3) die("Invalid 1D Hermite entry");
        int n = (int)j_i64(it->items[0]);
        j_bi(&man, it->items[1]);
        int sh = (int)j_i64(it->items[2]);
        if (n < 0 || (n % 2) != parity) die("1D Hermite parity violation");
        if (hv1_find(out, n) != NULL) die("Duplicate 1D Hermite index");
        br_set_dyadic(&val, &man, -sh);
        hv1_add(out, n, &val);
        if (n > *max_n) *max_n = n;
    }
    bi_clear(&man); br_clear(&val);
}

static void apply_1d_quad(HVec1 *out, const HVec1 *in, int alpha, bool is_p2) {
    hv1_clear(out);
    int s = is_p2 ? -1 : 1;
    BigRat sc, fac, prod, term;
    br_init(&sc); br_init(&fac); br_init(&prod); br_init(&term);
    if (is_p2) br_set_i64(&sc, alpha, 1);
    else br_set_i64(&sc, 1, alpha);
    for (size_t i = 0; i < in->n; i++) {
        int n = in->t[i].n;
        int dns[3] = { 2, 0, -2 };
        int64_t fnum[3] = { s, 2 * n + 1, (int64_t)s * n * (n - 1) };
        int64_t fden[3] = { 4, 2, 1 };
        for (int t = 0; t < 3; t++) {
            int nn = n + dns[t];
            if (nn < 0 || fnum[t] == 0) continue;
            br_set_i64(&fac, fnum[t], fden[t]);
            br_mul(&prod, &in->t[i].v, &fac);
            br_mul(&term, &prod, &sc);
            hv1_add(out, nn, &term);
        }
    }
    br_clear(&sc); br_clear(&fac); br_clear(&prod); br_clear(&term);
}

static void apply_dw_1d(HVec1 *out, const HVec1 *vd, int alpha, const BigRat *a_q) {
    HVec1 x2v, x4v, p2v;
    hv1_init(&x2v); hv1_init(&x4v); hv1_init(&p2v);
    apply_1d_quad(&x2v, vd, alpha, false);
    apply_1d_quad(&x4v, &x2v, alpha, false);
    apply_1d_quad(&p2v, vd, alpha, true);
    BigRat a2, neg2a2, a4, term;
    br_init(&a2); br_init(&neg2a2); br_init(&a4); br_init(&term);
    br_mul(&a2, a_q, a_q);
    br_mul_i64(&neg2a2, &a2, -2);
    br_mul(&a4, &a2, &a2);

    hv1_clear(out);
    for (size_t i = 0; i < p2v.n; i++) hv1_add(out, p2v.t[i].n, &p2v.t[i].v);
    for (size_t i = 0; i < x4v.n; i++) hv1_add(out, x4v.t[i].n, &x4v.t[i].v);
    for (size_t i = 0; i < x2v.n; i++) {
        br_mul(&term, &neg2a2, &x2v.t[i].v);
        hv1_add(out, x2v.t[i].n, &term);
    }
    for (size_t i = 0; i < vd->n; i++) {
        br_mul(&term, &a4, &vd->t[i].v);
        hv1_add(out, vd->t[i].n, &term);
    }
    hv1_clear(&x2v); hv1_clear(&x4v); hv1_clear(&p2v);
    br_clear(&a2); br_clear(&neg2a2); br_clear(&a4); br_clear(&term);
}

static void inner_1d_herm(BigRat *out, const HVec1 *d1, const HVec1 *d2, const BigInt *w1) {
    br_set_zero(out);
    BigRat w_r, prod, term;
    br_init(&w_r); br_init(&prod); br_init(&term);
    for (size_t i = 0; i < d1->n; i++) {
        const BigRat *v2 = hv1_find(d2, d1->t[i].n);
        if (!v2) continue;
        bi_copy(&w_r.num, &w1[d1->t[i].n]);
        bi_set_u64(&w_r.den, 1);
        br_mul(&prod, &d1->t[i].v, v2);
        br_mul(&term, &w_r, &prod);
        br_add(out, out, &term);
    }
    br_clear(&w_r); br_clear(&prod); br_clear(&term);
}

static void eval_dw_1d(const HVec1 *v, int alpha, const BigRat *a_q, const BigRat *beta, const BigInt *w1, BigRat *lb_out, BigRat *ub_out) {
    HVec1 Hv, res;
    hv1_init(&Hv); hv1_init(&res);
    apply_dw_1d(&Hv, v, alpha, a_q);
    BigRat nrm, vHv, eta, neg_eta, sv, rr, sig2, gap, corr;
    br_init(&nrm); br_init(&vHv); br_init(&eta); br_init(&neg_eta);
    br_init(&sv); br_init(&rr); br_init(&sig2); br_init(&gap); br_init(&corr);
    inner_1d_herm(&nrm, v, v, w1);
    if (nrm.num.sign <= 0) die("Zero-norm 1D Hermite vector");
    inner_1d_herm(&vHv, v, &Hv, w1);
    br_div(&eta, &vHv, &nrm);
    if (br_cmp(&eta, beta) >= 0) die("DW Rayleigh >= excited bound");
    br_copy(&neg_eta, &eta); br_neg(&neg_eta);
    for (size_t i = 0; i < Hv.n; i++) hv1_add(&res, Hv.t[i].n, &Hv.t[i].v);
    for (size_t i = 0; i < v->n; i++) {
        br_mul(&sv, &neg_eta, &v->t[i].v);
        hv1_add(&res, v->t[i].n, &sv);
    }
    inner_1d_herm(&rr, &res, &res, w1);
    br_div(&sig2, &rr, &nrm);
    br_sub(&gap, beta, &eta);
    br_div(&corr, &sig2, &gap);
    br_sub(lb_out, &eta, &corr);
    br_copy(ub_out, &eta);

    hv1_clear(&Hv); hv1_clear(&res);
    br_clear(&nrm); br_clear(&vHv); br_clear(&eta); br_clear(&neg_eta);
    br_clear(&sv); br_clear(&rr); br_clear(&sig2); br_clear(&gap); br_clear(&corr);
}

/* ============================================================================
 * 4. Top-Level --verify-all Driver (byte-for-byte identical to Python)
 * ============================================================================ */

static int run_verify_all(const char *results_dir) {
    Iv pi_m;
    iv_init(&pi_m);
    machin_pi_interval(&pi_m);

    size_t dlen = strlen(results_dir);
    size_t p_sz = dlen + 64;
    char *ym_path = (char *)xmalloc(p_sz);
    char *dw_path = (char *)xmalloc(p_sz);
    int n_ym = snprintf(ym_path, p_sz, "%s/ym_massgap_certs.json", results_dir);
    int n_dw = snprintf(dw_path, p_sz, "%s/dw_tunneling_certs.json", results_dir);
    if (n_ym < 0 || (size_t)n_ym >= p_sz || n_dw < 0 || (size_t)n_dw >= p_sz)
        die("results_dir path formatting overflow");

    JsonVal *ym_doc = json_load_file(ym_path);
    if (strcmp(j_str(j_get(ym_doc, "schema")), "yangmills_massgap_cert_v1") != 0)
        die("Invalid YM schema");

    Poly2 H_ym, H_b1;
    p2_init(&H_ym); p2_init(&H_b1);
    {
        BigRat one, q14, qm12;
        br_init(&one); br_init(&q14); br_init(&qm12);
        br_set_i64(&one, 1, 1); br_set_i64(&q14, 1, 4); br_set_i64(&qm12, -1, 2);
        Mon2 m_kx = {{0, 0, 1, -1}, {0, 0, 0, -1}};
        Mon2 m_ky = {{0, 0, 0, -1}, {0, 0, 1, -1}};
        Mon2 m_rxry = {{1, 0, 0, -1}, {1, 0, 0, -1}};
        Mon2 m_rx2 = {{2, 0, 0, -1}, {0, 0, 0, -1}};
        Mon2 m_ry2 = {{0, 0, 0, -1}, {2, 0, 0, -1}};
        p2_add_term(&H_ym, m_kx, &one);
        p2_add_term(&H_ym, m_ky, &one);
        p2_add_term(&H_ym, m_rxry, &one);
        p2_add_term(&H_b1, m_kx, &one);
        p2_add_term(&H_b1, m_ky, &one);
        p2_add_term(&H_b1, m_rx2, &q14);
        p2_add_term(&H_b1, m_ry2, &q14);
        p2_add_term(&H_b1, m_rxry, &qm12);
        br_clear(&one); br_clear(&q14); br_clear(&qm12);
    }

    const JsonVal *wsecs = j_get(ym_doc, "weyl_sectors");
    if (wsecs->type != J_ARR || wsecs->len != 4) die("Expected 4 Weyl sectors");

    typedef struct {
        const char *name;
        int dx, dy;
        bool sym_xy;
        const Poly2 *H;
        bool seen;
        BigRat E_lb;
        int blocks_pd;
    } SecSpec;

    SecSpec specs[4] = {
        {"A1_O1xO1", 1, 1, true,  &H_ym, false, {{0}, {0}}, 0},
        {"E_O3xO1",  3, 1, false, &H_ym, false, {{0}, {0}}, 0},
        {"B1_O3xO3", 3, 3, true,  &H_b1, false, {{0}, {0}}, 0},
        {"B2_O3xO3", 3, 3, true,  &H_ym, false, {{0}, {0}}, 0},
    };
    for (int i = 0; i < 4; i++) br_init(&specs[i].E_lb);

    int sec_order[4];
    for (size_t i = 0; i < 4; i++) {
        const JsonVal *sec = wsecs->items[i];
        const char *sname = j_str(j_get(sec, "name"));
        int idx = -1;
        for (int k = 0; k < 4; k++) {
            if (strcmp(sname, specs[k].name) == 0) { idx = k; break; }
        }
        if (idx < 0 || specs[idx].seen) die("Unexpected or duplicate Weyl sector");
        specs[idx].seen = true;
        sec_order[i] = idx;
        verify_weyl_sector(sec, specs[idx].dx, specs[idx].dy, specs[idx].sym_xy, specs[idx].H,
                           &specs[idx].E_lb, &specs[idx].blocks_pd);
    }

    const JsonVal *bf_ym = j_get(ym_doc, "box_bf");
    BigRat strip_mu, a1_e1_bf_lb, a1_e2_bf_lb;
    br_init(&strip_mu); br_init(&a1_e1_bf_lb); br_init(&a1_e2_bf_lb);
    verify_bf_cert(j_get(bf_ym, "strip"), "ym_strip", 0, &pi_m, NULL, NULL, &strip_mu);
    verify_bf_cert(j_get(bf_ym, "A1_E1"), "ym_2d_A1", 1, &pi_m, NULL, &strip_mu, &a1_e1_bf_lb);
    verify_bf_cert(j_get(bf_ym, "A1_E2"), "ym_2d_A1", 2, &pi_m, NULL, &strip_mu, &a1_e2_bf_lb);

    const JsonVal *h2 = j_get(ym_doc, "herm_2d");
    if (j_i64(j_get(h2, "alpha")) != 1) die("Expected 2D Hermite alpha=1");
    HVec2 v_a1_0, v_a1_1, v_e_0, v_b1_0, v_b2_0;
    hv2_init(&v_a1_0); hv2_init(&v_a1_1); hv2_init(&v_e_0); hv2_init(&v_b1_0); hv2_init(&v_b2_0);
    int max_idx = 0;
    parse_herm_2d(&v_a1_0, j_get(h2, "A1_E0"), 0, 0, +1, &max_idx);
    parse_herm_2d(&v_a1_1, j_get(h2, "A1_E1"), 0, 0, +1, &max_idx);
    parse_herm_2d(&v_e_0,  j_get(h2, "E_E0"),  1, 0,  0, &max_idx);
    parse_herm_2d(&v_b1_0, j_get(h2, "B1_E0"), 0, 0, -1, &max_idx);
    parse_herm_2d(&v_b2_0, j_get(h2, "B2_E0"), 1, 1, +1, &max_idx);
    BigRat a1_e1_rr_ub;
    br_init(&a1_e1_rr_ub);
    br_parse(&a1_e1_rr_ub, j_str(j_get(h2, "A1_E1_rr_ub")));

    int wlen = max_idx + 7;
    BigInt *w1 = (BigInt *)xmalloc((size_t)wlen * sizeof(BigInt));
    for (int k = 0; k < wlen; k++) bi_init(&w1[k]);
    bi_set_u64(&w1[0], 1);
    for (int k = 1; k < wlen; k++) bi_mul_u32(&w1[k], &w1[k - 1], (uint32_t)(2 * k));

    HVec2 Hv_a1_0, Hv_a1_1, Hv_tmp;
    hv2_init(&Hv_a1_0); hv2_init(&Hv_a1_1); hv2_init(&Hv_tmp);
    BigRat e0_a1_ub, sig2_a1_0, e1_a1_eta, sig2_a1_1, e0_e_ub, e0_b1_ub, e0_b2_ub, dummy;
    br_init(&e0_a1_ub); br_init(&sig2_a1_0); br_init(&e1_a1_eta); br_init(&sig2_a1_1);
    br_init(&e0_e_ub); br_init(&e0_b1_ub); br_init(&e0_b2_ub); br_init(&dummy);
    rayleigh_var_2d(&v_a1_0, w1, &Hv_a1_0, &e0_a1_ub, &sig2_a1_0);
    rayleigh_var_2d(&v_a1_1, w1, &Hv_a1_1, &e1_a1_eta, &sig2_a1_1);
    rayleigh_var_2d(&v_e_0,  w1, &Hv_tmp,  &e0_e_ub,  &dummy);
    rayleigh_var_2d(&v_b1_0, w1, &Hv_tmp,  &e0_b1_ub, &dummy);
    rayleigh_var_2d(&v_b2_0, w1, &Hv_tmp,  &e0_b2_ub, &dummy);

    BigRat S2[4], T2[4], M2[4];
    for (int i = 0; i < 4; i++) { br_init(&S2[i]); br_init(&T2[i]); br_init(&M2[i]); }
    inner_2d_herm(&S2[0], &v_a1_0, &v_a1_0, w1);
    inner_2d_herm(&S2[1], &v_a1_0, &v_a1_1, w1);
    inner_2d_herm(&S2[2], &v_a1_1, &v_a1_0, w1);
    inner_2d_herm(&S2[3], &v_a1_1, &v_a1_1, w1);
    inner_2d_herm(&T2[0], &v_a1_0, &Hv_a1_0, w1);
    inner_2d_herm(&T2[1], &v_a1_0, &Hv_a1_1, w1);
    inner_2d_herm(&T2[2], &v_a1_1, &Hv_a1_0, w1);
    inner_2d_herm(&T2[3], &v_a1_1, &Hv_a1_1, w1);
    for (int i = 0; i < 4; i++) {
        BigRat tmp;
        br_init(&tmp);
        br_mul(&tmp, &a1_e1_rr_ub, &S2[i]);
        br_sub(&M2[i], &tmp, &T2[i]);
        br_clear(&tmp);
    }
    if (!graded_bareiss_is_pd(2, S2, NULL)) die("2x2 A1 overlap S2 not PD");
    if (!graded_bareiss_is_pd(2, M2, NULL)) die("2x2 A1 Courant-Fischer mu*S2 - T2 not PD");

    BigRat e1_a1_tk_lb, e1_a1_lb, e0_a1_tk_lb, e0_a1_lb, gap, corr;
    br_init(&e1_a1_tk_lb); br_init(&e1_a1_lb); br_init(&e0_a1_tk_lb); br_init(&e0_a1_lb);
    br_init(&gap); br_init(&corr);

    if (br_cmp(&e1_a1_eta, &a1_e2_bf_lb) >= 0) die("E1(A1) eta >= E2(A1) bound");
    br_sub(&gap, &a1_e2_bf_lb, &e1_a1_eta);
    br_div(&corr, &sig2_a1_1, &gap);
    br_sub(&e1_a1_tk_lb, &e1_a1_eta, &corr);
    br_copy(&e1_a1_lb, (br_cmp(&e1_a1_tk_lb, &a1_e1_bf_lb) > 0) ? &e1_a1_tk_lb : &a1_e1_bf_lb);

    if (br_cmp(&e0_a1_ub, &e1_a1_lb) >= 0) die("E0(A1) eta >= E1(A1) bound");
    br_sub(&gap, &e1_a1_lb, &e0_a1_ub);
    br_div(&corr, &sig2_a1_0, &gap);
    br_sub(&e0_a1_tk_lb, &e0_a1_ub, &corr);
    br_copy(&e0_a1_lb, (br_cmp(&e0_a1_tk_lb, &specs[0].E_lb) > 0) ? &e0_a1_tk_lb : &specs[0].E_lb);

    const BigRat *e0_e_lb = &specs[1].E_lb;
    const BigRat *e0_b1_lb = &specs[2].E_lb;
    const BigRat *e0_b2_lb = &specs[3].E_lb;

    if (!(br_cmp(&e0_a1_lb, &e0_a1_ub) <= 0 && br_cmp(&e0_a1_ub, e0_e_lb) < 0 && br_cmp(e0_e_lb, &e0_e_ub) <= 0))
        die("Failed strict separation E0(A1) < E0(E)");
    if (!(br_cmp(&e0_e_ub, &a1_e1_bf_lb) < 0 && br_cmp(&e0_e_ub, &e1_a1_lb) < 0 && br_cmp(&e1_a1_lb, &a1_e1_rr_ub) <= 0))
        die("Failed unconditional E0(E) < E1(A1)");
    if (!(br_cmp(&e0_e_ub, e0_b1_lb) < 0 && br_cmp(e0_b1_lb, &e0_b1_ub) <= 0))
        die("Failed unconditional E0(E) < min(E0(B1), E0(A2))");
    if (!(br_cmp(&e0_e_ub, e0_b2_lb) < 0 && br_cmp(e0_b2_lb, &e0_b2_ub) <= 0))
        die("Failed unconditional E0(E) < min(E0(B2), E0(A2))");

    BigRat gap_ym_lb, gap_ym_ub;
    br_init(&gap_ym_lb); br_init(&gap_ym_ub);
    br_sub(&gap_ym_lb, e0_e_lb, &e0_a1_ub);
    br_sub(&gap_ym_ub, &e0_e_ub, &e0_a1_lb);
    if (gap_ym_lb.num.sign <= 0 || br_cmp(&gap_ym_ub, &gap_ym_lb) < 0)
        die("2D YM mass gap bracket invalid");

    /* Part B: 1D Double-Well Instanton Tunneling */
    JsonVal *dw_doc = json_load_file(dw_path);
    if (strcmp(j_str(j_get(dw_doc, "schema")), "dw_tunneling_cert_v1") != 0)
        die("Invalid DW schema");
    const JsonVal *barriers = j_get(dw_doc, "barriers");
    if (barriers->type != J_ARR || barriers->len != 5) die("Expected 5 DW barriers");
    const int64_t exp_an[5] = {1, 3, 2, 5, 3};
    const int64_t exp_ad[5] = {1, 2, 1, 2, 1};

    typedef struct {
        char *a_s, *be_s, *bo_s;
        char *e0_lo, *e0_hi, *e1_lo, *e1_hi, *g_lo, *g_hi;
    } DwOut;
    DwOut dw_out[5];

    for (int bi = 0; bi < 5; bi++) {
        const JsonVal *item = barriers->items[bi];
        BigRat a_q, exp_a, beta_e, beta_o, e0_lb, e0_ub, e1_lb, e1_ub, g_lb, g_ub;
        br_init(&a_q); br_init(&exp_a); br_init(&beta_e); br_init(&beta_o);
        br_init(&e0_lb); br_init(&e0_ub); br_init(&e1_lb); br_init(&e1_ub);
        br_init(&g_lb); br_init(&g_ub);
        br_parse(&a_q, j_str(j_get(item, "a")));
        br_set_i64(&exp_a, exp_an[bi], exp_ad[bi]);
        if (!br_eq(&a_q, &exp_a)) die("DW barrier value/order mismatch");
        int alpha = (int)j_i64(j_get(item, "alpha"));
        if (alpha < 1) die("Invalid DW Hermite alpha");

        verify_bf_cert(j_get(item, "bf_even"), "dw_even", 1, &pi_m, &a_q, NULL, &beta_e);
        verify_bf_cert(j_get(item, "bf_odd"),  "dw_odd",  1, &pi_m, &a_q, NULL, &beta_o);

        HVec1 ve, vo;
        hv1_init(&ve); hv1_init(&vo);
        int max_n = 0;
        parse_herm_1d(&ve, j_get(item, "even_vec"), 0, &max_n);
        parse_herm_1d(&vo, j_get(item, "odd_vec"),  1, &max_n);
        int w1len = max_n + 7;
        BigInt *w1_dw = (BigInt *)xmalloc((size_t)w1len * sizeof(BigInt));
        for (int k = 0; k < w1len; k++) bi_init(&w1_dw[k]);
        bi_set_u64(&w1_dw[0], 1);
        for (int k = 1; k < w1len; k++) bi_mul_u32(&w1_dw[k], &w1_dw[k - 1], (uint32_t)(2 * k));

        eval_dw_1d(&ve, alpha, &a_q, &beta_e, w1_dw, &e0_lb, &e0_ub);
        eval_dw_1d(&vo, alpha, &a_q, &beta_o, w1_dw, &e1_lb, &e1_ub);
        br_sub(&g_lb, &e1_lb, &e0_ub);
        br_sub(&g_ub, &e1_ub, &e0_lb);
        if (g_lb.num.sign <= 0 || br_cmp(&g_ub, &g_lb) < 0)
            die("DW tunneling gap not strictly positive");

        dw_out[bi].a_s = br_to_frac_str(&a_q);
        dw_out[bi].be_s = br_to_frac_str(&beta_e);
        dw_out[bi].bo_s = br_to_frac_str(&beta_o);
        dw_out[bi].e0_lo = br_to_dec10(&e0_lb, false);
        dw_out[bi].e0_hi = br_to_dec10(&e0_ub, true);
        dw_out[bi].e1_lo = br_to_dec10(&e1_lb, false);
        dw_out[bi].e1_hi = br_to_dec10(&e1_ub, true);
        dw_out[bi].g_lo = br_to_sci12(&g_lb, false);
        dw_out[bi].g_hi = br_to_sci12(&g_ub, true);

        for (int k = 0; k < w1len; k++) bi_clear(&w1_dw[k]);
        free(w1_dw);
        hv1_clear(&ve); hv1_clear(&vo);
        br_clear(&a_q); br_clear(&exp_a); br_clear(&beta_e); br_clear(&beta_o);
        br_clear(&e0_lb); br_clear(&e0_ub); br_clear(&e1_lb); br_clear(&e1_ub);
        br_clear(&g_lb); br_clear(&g_ub);
    }

    /* Emit JSON receipt byte-for-byte identical to Python json.dumps(indent=2) */
    printf("{\n");
    printf("  \"schema\": \"yangmills_massgap_tunneling_receipt_v1\",\n");
    printf("  \"ym_2d\": {\n");
    printf("    \"weyl_sectors\": [\n");
    for (int i = 0; i < 4; i++) {
        SecSpec *sp = &specs[sec_order[i]];
        char *fs = br_to_frac_str(&sp->E_lb);
        char *ds = br_to_dec10(&sp->E_lb, false);
        printf("      {\n");
        printf("        \"name\": \"%s\",\n", sp->name);
        printf("        \"dx\": %d,\n", sp->dx);
        printf("        \"dy\": %d,\n", sp->dy);
        printf("        \"sym_xy\": %s,\n", sp->sym_xy ? "true" : "false");
        printf("        \"E_lb\": \"%s\",\n", fs);
        printf("        \"E_lb_dec10\": \"%s\",\n", ds);
        printf("        \"blocks_pd\": %d,\n", sp->blocks_pd);
        printf("        \"weyl_residual_terms\": 0\n");
        printf("      }%s\n", (i < 3) ? "," : "");
        free(fs); free(ds);
    }
    printf("    ],\n");
    {
        char *s1 = br_to_frac_str(&strip_mu);
        char *s2 = br_to_frac_str(&a1_e1_bf_lb);
        char *s3 = br_to_frac_str(&a1_e2_bf_lb);
        printf("    \"box_bf\": {\n");
        printf("      \"strip_mu\": \"%s\",\n", s1);
        printf("      \"A1_E1_lb\": \"%s\",\n", s2);
        printf("      \"A1_E2_lb\": \"%s\"\n", s3);
        printf("    },\n");
        free(s1); free(s2); free(s3);
    }
    {
        char *h_e0u = br_to_dec10(&e0_a1_ub, true);
        char *h_e0l = br_to_dec10(&e0_a1_tk_lb, false);
        char *h_e1r = br_to_frac_str(&a1_e1_rr_ub);
        char *h_e1l = br_to_dec10(&e1_a1_tk_lb, false);
        char *h_ee  = br_to_dec10(&e0_e_ub, true);
        char *h_eb1 = br_to_dec10(&e0_b1_ub, true);
        char *h_eb2 = br_to_dec10(&e0_b2_ub, true);
        printf("    \"herm_2d\": {\n");
        printf("      \"E0_A1_ub_dec10\": \"%s\",\n", h_e0u);
        printf("      \"E0_A1_tk_lb_dec10\": \"%s\",\n", h_e0l);
        printf("      \"E1_A1_rr_ub\": \"%s\",\n", h_e1r);
        printf("      \"E1_A1_tk_lb_dec10\": \"%s\",\n", h_e1l);
        printf("      \"E0_E_ub_dec10\": \"%s\",\n", h_ee);
        printf("      \"E0_B1_ub_dec10\": \"%s\",\n", h_eb1);
        printf("      \"E0_B2_ub_dec10\": \"%s\"\n", h_eb2);
        printf("    },\n");
        free(h_e0u); free(h_e0l); free(h_e1r); free(h_e1l);
        free(h_ee); free(h_eb1); free(h_eb2);
    }
    {
        char *e0l = br_to_dec10(&e0_a1_lb, false);
        char *e0u = br_to_dec10(&e0_a1_ub, true);
        char *e1l = br_to_dec10(e0_e_lb, false);
        char *e1u = br_to_dec10(&e0_e_ub, true);
        char *gl  = br_to_dec10(&gap_ym_lb, false);
        char *gu  = br_to_dec10(&gap_ym_ub, true);
        printf("    \"unconditional_ordering_verified\": true,\n");
        printf("    \"E0_dec10\": [\n      \"%s\",\n      \"%s\"\n    ],\n", e0l, e0u);
        printf("    \"E1_dec10\": [\n      \"%s\",\n      \"%s\"\n    ],\n", e1l, e1u);
        printf("    \"mass_gap_dec10\": [\n      \"%s\",\n      \"%s\"\n    ]\n", gl, gu);
        free(e0l); free(e0u); free(e1l); free(e1u); free(gl); free(gu);
    }
    printf("  },\n");
    printf("  \"dw_1d_tunneling\": [\n");
    for (int bi = 0; bi < 5; bi++) {
        printf("    {\n");
        printf("      \"a\": \"%s\",\n", dw_out[bi].a_s);
        printf("      \"beta_even_lb\": \"%s\",\n", dw_out[bi].be_s);
        printf("      \"beta_odd_lb\": \"%s\",\n", dw_out[bi].bo_s);
        printf("      \"E0_even_dec10\": [\n        \"%s\",\n        \"%s\"\n      ],\n", dw_out[bi].e0_lo, dw_out[bi].e0_hi);
        printf("      \"E1_odd_dec10\": [\n        \"%s\",\n        \"%s\"\n      ],\n", dw_out[bi].e1_lo, dw_out[bi].e1_hi);
        printf("      \"gap_sci12\": [\n        \"%s\",\n        \"%s\"\n      ],\n", dw_out[bi].g_lo, dw_out[bi].g_hi);
        printf("      \"gap_strictly_positive\": true\n");
        printf("    }%s\n", (bi < 4) ? "," : "");
        free(dw_out[bi].a_s); free(dw_out[bi].be_s); free(dw_out[bi].bo_s);
        free(dw_out[bi].e0_lo); free(dw_out[bi].e0_hi);
        free(dw_out[bi].e1_lo); free(dw_out[bi].e1_hi);
        free(dw_out[bi].g_lo); free(dw_out[bi].g_hi);
    }
    printf("  ],\n");
    printf("  \"status\": \"ALL_CERTIFICATES_VERIFIED\"\n");
    printf("}\n");

    /* Full cleanup for LeakSanitizer */
    for (int i = 0; i < 4; i++) {
        br_clear(&specs[i].E_lb);
        br_clear(&S2[i]); br_clear(&T2[i]); br_clear(&M2[i]);
    }
    for (int k = 0; k < wlen; k++) bi_clear(&w1[k]);
    free(w1);
    hv2_clear(&v_a1_0); hv2_clear(&v_a1_1); hv2_clear(&v_e_0); hv2_clear(&v_b1_0); hv2_clear(&v_b2_0);
    hv2_clear(&Hv_a1_0); hv2_clear(&Hv_a1_1); hv2_clear(&Hv_tmp);
    br_clear(&strip_mu); br_clear(&a1_e1_bf_lb); br_clear(&a1_e2_bf_lb); br_clear(&a1_e1_rr_ub);
    br_clear(&e0_a1_ub); br_clear(&sig2_a1_0); br_clear(&e1_a1_eta); br_clear(&sig2_a1_1);
    br_clear(&e0_e_ub); br_clear(&e0_b1_ub); br_clear(&e0_b2_ub); br_clear(&dummy);
    br_clear(&e1_a1_tk_lb); br_clear(&e1_a1_lb); br_clear(&e0_a1_tk_lb); br_clear(&e0_a1_lb);
    br_clear(&gap); br_clear(&corr); br_clear(&gap_ym_lb); br_clear(&gap_ym_ub);
    p2_clear(&H_ym); p2_clear(&H_b1);
    json_free(ym_doc); json_free(dw_doc);
    free(ym_path); free(dw_path);
    iv_clear(&pi_m);
    return 0;
}

/* ============================================================================
 * 5. --bench-graded: C11 Graded Diagonal Congruence vs Raw Bareiss Benchmark
 * ============================================================================ */

static uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) die("clock_gettime failed");
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int run_bench_graded(const char *json_path) {
    JsonVal *doc = json_load_file(json_path);
    const JsonVal *bm = j_get(doc, "graded_bench_matrices");
    if (bm->type != J_ARR || bm->len == 0) die("No graded_bench_matrices found");
    size_t nm = bm->len;
    int *ns = (int *)xmalloc(nm * sizeof(int));
    BigRat **mats = (BigRat **)xmalloc(nm * sizeof(BigRat *));
    for (size_t k = 0; k < nm; k++) {
        const JsonVal *item = bm->items[k];
        int n = (int)j_i64(j_get(item, "n"));
        ns[k] = n;
        const JsonVal *jmat = j_get(item, "matrix");
        if (jmat->type != J_ARR || (int)jmat->len != n) die("Bench matrix dim mismatch");
        mats[k] = (BigRat *)xmalloc((size_t)(n * n) * sizeof(BigRat));
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                br_init(&mats[k][i * n + j]);
                br_parse(&mats[k][i * n + j], j_str(jmat->items[i]->items[j]));
            }
        }
    }

    uint64_t raw_bits_sum = 0, graded_bits_sum = 0;
    int pd_count = 0;
    for (size_t k = 0; k < nm; k++) {
        size_t rb = 0, gb = 0;
        bool r_ok = raw_bareiss_is_pd(ns[k], mats[k], &rb);
        bool g_ok = graded_bareiss_is_pd(ns[k], mats[k], &gb);
        if (r_ok != g_ok) die("Raw vs Graded Bareiss PD verdict mismatch");
        if (g_ok) pd_count++;
        raw_bits_sum += rb;
        graded_bits_sum += gb;
    }

    const int reps = 5;
    uint64_t t0 = now_ns();
    for (int r = 0; r < reps; r++) {
        for (size_t k = 0; k < nm; k++) {
            if (!raw_bareiss_is_pd(ns[k], mats[k], NULL)) die("Unexpected non-PD in raw bench");
        }
    }
    uint64_t t1 = now_ns();
    for (int r = 0; r < reps; r++) {
        for (size_t k = 0; k < nm; k++) {
            if (!graded_bareiss_is_pd(ns[k], mats[k], NULL)) die("Unexpected non-PD in graded bench");
        }
    }
    uint64_t t2 = now_ns();

    uint64_t raw_ns = (t1 > t0) ? (t1 - t0) : 1;
    uint64_t graded_ns = (t2 > t1) ? (t2 - t1) : 1;
    uint64_t speedup_x100 = (raw_ns * 100ULL) / graded_ns;
    uint64_t bitred_x100 = (raw_bits_sum * 100ULL) / (graded_bits_sum ? graded_bits_sum : 1);
    uint64_t avg_raw_x10 = (raw_bits_sum * 10ULL) / nm;
    uint64_t avg_graded_x10 = (graded_bits_sum * 10ULL) / nm;

    printf("{\n");
    printf("  \"schema\": \"c11_graded_bareiss_benchmark_v1\",\n");
    printf("  \"n_matrices\": %zu,\n", nm);
    printf("  \"reps\": %d,\n", reps);
    printf("  \"pd_verified\": %d,\n", pd_count);
    printf("  \"raw_total_us\": %llu,\n", (unsigned long long)(raw_ns / 1000ULL));
    printf("  \"graded_total_us\": %llu,\n", (unsigned long long)(graded_ns / 1000ULL));
    printf("  \"c11_speedup_factor\": \"%llu.%02llux\",\n",
           (unsigned long long)(speedup_x100 / 100ULL), (unsigned long long)(speedup_x100 % 100ULL));
    printf("  \"avg_raw_peak_bits\": \"%llu.%llu\",\n",
           (unsigned long long)(avg_raw_x10 / 10ULL), (unsigned long long)(avg_raw_x10 % 10ULL));
    printf("  \"avg_graded_peak_bits\": \"%llu.%llu\",\n",
           (unsigned long long)(avg_graded_x10 / 10ULL), (unsigned long long)(avg_graded_x10 % 10ULL));
    printf("  \"bit_width_reduction_factor\": \"%llu.%02llux\"\n",
           (unsigned long long)(bitred_x100 / 100ULL), (unsigned long long)(bitred_x100 % 100ULL));
    printf("}\n");

    for (size_t k = 0; k < nm; k++) {
        int n = ns[k];
        for (int i = 0; i < n * n; i++) br_clear(&mats[k][i]);
        free(mats[k]);
    }
    free(mats); free(ns);
    json_free(doc);

    if (speedup_x100 < 300ULL) die("C11 graded speedup below 3.00x threshold");
    if (bitred_x100 < 300ULL) die("C11 graded bit-width reduction below 3.00x threshold");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--verify-all") == 0) {
        return run_verify_all(argv[2]);
    }
    if (argc == 3 && strcmp(argv[1], "--bench-graded") == 0) {
        return run_bench_graded(argv[2]);
    }
    fprintf(stderr, "Usage:\n  %s --verify-all <results_dir>\n  %s --bench-graded <wilkinson_json>\n",
            argv[0], argv[0]);
    return 2;
}
