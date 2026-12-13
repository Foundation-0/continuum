/* Strict ISO C11 (-std=c11 -Wall -Wextra -Werror -pedantic)
 * Targets hosted ISO C11 implementations providing <stdint.h> exact-width
 * uint32_t and uint64_t types with INT_MAX <= INT64_MAX (enforced below via
 * _Static_assert; no nonstandard compiler extensions).
 * Arbitrary-precision rational verifier, 88-mutant suite, and kernel benchmark for
 * Caelis x HoloSphere x Sleep Resolvent (d=3, d=4 Faddeev-LeVerrier,
 * Cnidarian/Ridge Foster leverage & S^3 quadrature, Schmitt-Cayley SU(2) frame-lock).
 */

#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

_Static_assert(INT_MAX <= INT64_MAX,
               "requires int width <= 64 bits so uint64_t never promotes to signed int");

/* ============================================================================
 * 1. Arbitrary-Precision Signed BigInt & Canonical Rational (Chunked Arena, ISO C11)
 * ============================================================================ */

#define BI_SLAB_MIN_WORDS ((size_t)65536)

typedef struct BiSlab {
    struct BiSlab *next;
    size_t cap;
    size_t used;
    uint32_t *words;
} BiSlab;

typedef struct {
    BiSlab *slab;
    size_t used;
} BiMark;

typedef struct {
    bool neg;
    size_t len;           /* number of significant 32-bit limbs (0 => zero) */
    const uint32_t *d;    /* immutable slice inside chunked arena (NULL when len == 0) */
} BigInt;

typedef struct {
    BigInt num;
    BigInt den; /* strictly positive, gcd(|num|, den) == 1 */
} Rat;

static BiSlab *g_bi_head = NULL;
static BiSlab *g_bi_cur = NULL;

static void bi_arena_destroy(void) {
    BiSlab *p = g_bi_head;
    while (p) {
        BiSlab *nxt = p->next;
        free(p->words);
        free(p);
        p = nxt;
    }
    g_bi_head = NULL;
    g_bi_cur = NULL;
}

static void die_fatal(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    bi_arena_destroy();
    exit(2);
}

static BiSlab *bi_slab_new(size_t cap) {
    if (cap < BI_SLAB_MIN_WORDS) {
        cap = BI_SLAB_MIN_WORDS;
    }
    if (cap > SIZE_MAX / sizeof(uint32_t)) {
        die_fatal("BigInt slab size overflow");
    }
    BiSlab *s = (BiSlab *)malloc(sizeof(BiSlab));
    if (!s) {
        die_fatal("BigInt slab header allocation failed");
    }
    s->words = (uint32_t *)malloc(cap * sizeof(uint32_t));
    if (!s->words) {
        free(s);
        die_fatal("BigInt slab data allocation failed");
    }
    s->next = NULL;
    s->cap = cap;
    s->used = 0;
    return s;
}

static uint32_t *bi_arena_alloc(size_t nwords) {
    if (nwords == 0) {
        return NULL;
    }
    if (!g_bi_cur) {
        g_bi_head = bi_slab_new(nwords);
        g_bi_cur = g_bi_head;
    } else if (nwords > g_bi_cur->cap - g_bi_cur->used) {
        if (g_bi_cur->next && g_bi_cur->next->cap >= nwords) {
            g_bi_cur = g_bi_cur->next;
            g_bi_cur->used = 0;
        } else {
            BiSlab *ns = bi_slab_new(nwords);
            ns->next = g_bi_cur->next;
            g_bi_cur->next = ns;
            g_bi_cur = ns;
        }
    }
    uint32_t *ptr = g_bi_cur->words + g_bi_cur->used;
    g_bi_cur->used += nwords;
    return ptr;
}

static BiMark bi_arena_mark(void) {
    BiMark m;
    m.slab = g_bi_cur;
    m.used = g_bi_cur ? g_bi_cur->used : 0;
    return m;
}

static void bi_arena_rewind(BiMark m) {
    if (!m.slab) {
        if (!g_bi_head) {
            return;
        }
        BiSlab *p = g_bi_head->next;
        while (p) {
            BiSlab *nxt = p->next;
            free(p->words);
            free(p);
            p = nxt;
        }
        g_bi_head->next = NULL;
        g_bi_head->used = 0;
        g_bi_cur = g_bi_head;
        return;
    }
    BiSlab *p = m.slab->next;
    while (p) {
        BiSlab *nxt = p->next;
        free(p->words);
        free(p);
        p = nxt;
    }
    m.slab->next = NULL;
    m.slab->used = m.used;
    g_bi_cur = m.slab;
}

static bool bi_is_zero(const BigInt *a) {
    return a->len == 0;
}

static BigInt bi_zero(void) {
    BigInt r;
    r.neg = false;
    r.len = 0;
    r.d = NULL;
    return r;
}

static BigInt bi_wrap(bool neg, const uint32_t *d, size_t len) {
    while (len > 0 && d[len - 1] == 0u) {
        len--;
    }
    if (len == 0) {
        return bi_zero();
    }
    BigInt r;
    r.neg = neg;
    r.len = len;
    r.d = d;
    return r;
}

static BigInt bi_from_limbs(bool neg, const uint32_t *src, size_t len) {
    while (len > 0 && src[len - 1] == 0u) {
        len--;
    }
    if (len == 0) {
        return bi_zero();
    }
    uint32_t *dst = bi_arena_alloc(len);
    memcpy(dst, src, len * sizeof(uint32_t));
    BigInt r;
    r.neg = neg;
    r.len = len;
    r.d = dst;
    return r;
}

static BigInt bi_from_u64(uint64_t mag) {
    if (mag == 0u) {
        return bi_zero();
    }
    uint32_t lo = (uint32_t)(mag & UINT64_C(0xffffffff));
    uint32_t hi = (uint32_t)(mag >> 32);
    size_t len = (hi != 0u) ? 2u : 1u;
    uint32_t *d = bi_arena_alloc(len);
    d[0] = lo;
    if (hi != 0u) {
        d[1] = hi;
    }
    BigInt r;
    r.neg = false;
    r.len = len;
    r.d = d;
    return r;
}

static BigInt bi_from_i64(int64_t v) {
    if (v == 0) {
        return bi_zero();
    }
    uint64_t mag;
    bool neg = false;
    if (v < 0) {
        neg = true;
        mag = (uint64_t)(-(v + 1)) + 1u;
    } else {
        mag = (uint64_t)v;
    }
    BigInt r = bi_from_u64(mag);
    r.neg = neg;
    return r;
}

static BigInt bi_pow2(size_t bits) {
    size_t w = bits / 32u;
    size_t b = bits % 32u;
    if (w == SIZE_MAX) {
        die_fatal("BigInt pow2 size overflow");
    }
    size_t len = w + 1u;
    uint32_t *d = bi_arena_alloc(len);
    memset(d, 0, len * sizeof(uint32_t));
    d[w] = (uint32_t)(UINT64_C(1) << b);
    BigInt r;
    r.neg = false;
    r.len = len;
    r.d = d;
    return r;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) {
        return (a->len < b->len) ? -1 : 1;
    }
    for (size_t i = a->len; i > 0; --i) {
        if (a->d[i - 1] < b->d[i - 1]) {
            return -1;
        }
        if (a->d[i - 1] > b->d[i - 1]) {
            return 1;
        }
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->len == 0 && b->len == 0) {
        return 0;
    }
    if (a->len == 0) {
        return b->neg ? 1 : -1;
    }
    if (b->len == 0) {
        return a->neg ? -1 : 1;
    }
    if (a->neg != b->neg) {
        return a->neg ? -1 : 1;
    }
    int c = bi_cmp_abs(a, b);
    return a->neg ? -c : c;
}

static BigInt bi_abs(BigInt a) {
    a.neg = false;
    return a;
}

static BigInt bi_neg(BigInt a) {
    if (a.len != 0) {
        a.neg = !a.neg;
    }
    return a;
}

static BigInt bi_add_abs(const BigInt *a, const BigInt *b) {
    size_t n = (a->len > b->len) ? a->len : b->len;
    if (n == 0) {
        return bi_zero();
    }
    if (n == SIZE_MAX) {
        die_fatal("BigInt addition size overflow");
    }
    uint32_t *d = bi_arena_alloc(n + 1u);
    uint64_t carry = 0;
    for (size_t i = 0; i < n; ++i) {
        uint64_t av = (i < a->len) ? (uint64_t)a->d[i] : 0u;
        uint64_t bv = (i < b->len) ? (uint64_t)b->d[i] : 0u;
        uint64_t s = av + bv + carry;
        d[i] = (uint32_t)(s & UINT64_C(0xffffffff));
        carry = s >> 32;
    }
    d[n] = (uint32_t)carry;
    return bi_wrap(false, d, n + 1u);
}

/* Requires |a| >= |b| */
static BigInt bi_sub_abs(const BigInt *a, const BigInt *b) {
    if (a->len == 0) {
        return bi_zero();
    }
    uint32_t *d = bi_arena_alloc(a->len);
    uint64_t borrow = 0;
    for (size_t i = 0; i < a->len; ++i) {
        uint64_t av = (uint64_t)a->d[i];
        uint64_t bv = ((i < b->len) ? (uint64_t)b->d[i] : 0u) + borrow;
        if (av < bv) {
            d[i] = (uint32_t)((av + (UINT64_C(1) << 32)) - bv);
            borrow = 1;
        } else {
            d[i] = (uint32_t)(av - bv);
            borrow = 0;
        }
    }
    return bi_wrap(false, d, a->len);
}

static BigInt bi_add(const BigInt *a, const BigInt *b) {
    if (a->len == 0) {
        return *b;
    }
    if (b->len == 0) {
        return *a;
    }
    BigInt r;
    if (a->neg == b->neg) {
        r = bi_add_abs(a, b);
        if (r.len != 0) {
            r.neg = a->neg;
        }
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            return bi_zero();
        } else if (c > 0) {
            r = bi_sub_abs(a, b);
            if (r.len != 0) {
                r.neg = a->neg;
            }
        } else {
            r = bi_sub_abs(b, a);
            if (r.len != 0) {
                r.neg = b->neg;
            }
        }
    }
    return r;
}

static BigInt bi_sub(const BigInt *a, const BigInt *b) {
    BigInt nb = bi_neg(*b);
    return bi_add(a, &nb);
}

static BigInt bi_mul(const BigInt *a, const BigInt *b) {
    if (a->len == 0 || b->len == 0) {
        return bi_zero();
    }
    if (a->len > SIZE_MAX - b->len) {
        die_fatal("BigInt multiplication size overflow");
    }
    size_t out_len = a->len + b->len;
    uint32_t *d = bi_arena_alloc(out_len);
    memset(d, 0, out_len * sizeof(uint32_t));
    for (size_t i = 0; i < a->len; ++i) {
        if (a->d[i] == 0u) {
            continue;
        }
        uint64_t ai = (uint64_t)a->d[i];
        uint64_t carry = 0;
        for (size_t j = 0; j < b->len; ++j) {
            uint64_t prod = ai * (uint64_t)b->d[j] + (uint64_t)d[i + j] + carry;
            d[i + j] = (uint32_t)(prod & UINT64_C(0xffffffff));
            carry = prod >> 32;
        }
        d[i + b->len] = (uint32_t)carry;
    }
    return bi_wrap(a->neg != b->neg, d, out_len);
}

static size_t bi_bitlen(const BigInt *a) {
    if (a->len == 0) {
        return 0;
    }
    uint32_t w = a->d[a->len - 1];
    size_t b = 0;
    while (w != 0u) {
        w >>= 1;
        b++;
    }
    if (a->len - 1u > (SIZE_MAX - b) / 32u) {
        die_fatal("BigInt bitlen overflow");
    }
    return (a->len - 1u) * 32u + b;
}

/* Unsigned magnitude division: |a| = q * |b| + rem */
static void bi_divmod_abs(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    if (b->len == 0) {
        die_fatal("BigInt division by zero");
    }
    if (bi_cmp_abs(a, b) < 0) {
        if (q_out) {
            *q_out = bi_zero();
        }
        if (r_out) {
            *r_out = bi_abs(*a);
        }
        return;
    }
    if (b->len == 1) {
        uint64_t dv = (uint64_t)b->d[0];
        uint32_t *qd = q_out ? bi_arena_alloc(a->len) : NULL;
        uint64_t rem = 0;
        for (size_t i = a->len; i > 0; --i) {
            uint64_t cur = (rem << 32) | (uint64_t)a->d[i - 1];
            if (qd) {
                qd[i - 1] = (uint32_t)(cur / dv);
            }
            rem = cur % dv;
        }
        if (q_out) {
            *q_out = bi_wrap(false, qd, a->len);
        }
        if (r_out) {
            *r_out = bi_from_u64(rem);
        }
        return;
    }
    size_t nbits = bi_bitlen(a);
    if (b->len >= SIZE_MAX / sizeof(uint32_t)) {
        die_fatal("BigInt divmod scratch size overflow");
    }
    size_t rcap = b->len + 1u;
    uint32_t *rem = (uint32_t *)calloc(rcap, sizeof(uint32_t));
    if (!rem) {
        die_fatal("BigInt divmod scratch allocation failed");
    }
    size_t rlen = 0;
    uint32_t *qd = q_out ? bi_arena_alloc(a->len) : NULL;
    if (qd) {
        memset(qd, 0, a->len * sizeof(uint32_t));
    }
    for (size_t bit = nbits; bit > 0; --bit) {
        size_t idx = bit - 1u;
        uint32_t carry = (uint32_t)(((uint64_t)a->d[idx / 32u] >> (idx % 32u)) & UINT64_C(1));
        for (size_t j = 0; j < rlen; ++j) {
            uint32_t next_c = (uint32_t)((uint64_t)rem[j] >> 31);
            rem[j] = (uint32_t)((((uint64_t)rem[j] << 1) | (uint64_t)carry) & UINT64_C(0xffffffff));
            carry = next_c;
        }
        if (carry != 0u) {
            rem[rlen++] = carry;
        }
        bool ge = false;
        if (rlen > b->len) {
            ge = true;
        } else if (rlen == b->len) {
            ge = true;
            for (size_t j = rlen; j > 0; --j) {
                if (rem[j - 1] < b->d[j - 1]) {
                    ge = false;
                    break;
                }
                if (rem[j - 1] > b->d[j - 1]) {
                    ge = true;
                    break;
                }
            }
        }
        if (ge) {
            uint64_t borrow = 0;
            for (size_t j = 0; j < rlen; ++j) {
                uint64_t av = (uint64_t)rem[j];
                uint64_t bv = ((j < b->len) ? (uint64_t)b->d[j] : 0u) + borrow;
                if (av < bv) {
                    rem[j] = (uint32_t)((av + (UINT64_C(1) << 32)) - bv);
                    borrow = 1;
                } else {
                    rem[j] = (uint32_t)(av - bv);
                    borrow = 0;
                }
            }
            while (rlen > 0 && rem[rlen - 1] == 0u) {
                rlen--;
            }
            if (qd) {
                qd[idx / 32u] |= (uint32_t)(UINT64_C(1) << (idx % 32u));
            }
        }
    }
    if (q_out) {
        *q_out = bi_wrap(false, qd, a->len);
    }
    if (r_out) {
        *r_out = bi_from_limbs(false, rem, rlen);
    }
    free(rem);
}

static BigInt bi_gcd_abs(BigInt a, BigInt b) {
    a.neg = false;
    b.neg = false;
    BiMark mk = bi_arena_mark();
    while (b.len != 0) {
        BigInt rem;
        bi_divmod_abs(&a, &b, NULL, &rem);
        a = b;
        b = rem;
    }
    if (a.len == 0) {
        bi_arena_rewind(mk);
        return bi_zero();
    }
    size_t glen = a.len;
    if (glen > SIZE_MAX / sizeof(uint32_t)) {
        die_fatal("BigInt gcd temporary size overflow");
    }
    uint32_t *tmp = (uint32_t *)malloc(glen * sizeof(uint32_t));
    if (!tmp) {
        die_fatal("BigInt gcd temporary allocation failed");
    }
    memcpy(tmp, a.d, glen * sizeof(uint32_t));
    bi_arena_rewind(mk);
    BigInt res = bi_from_limbs(false, tmp, glen);
    free(tmp);
    return res;
}

static char *bi_to_str_alloc(const BigInt *a) {
    if (a->len == 0) {
        char *z = (char *)malloc(2);
        if (!z) {
            die_fatal("bi_to_str_alloc OOM");
        }
        z[0] = '0';
        z[1] = '\0';
        return z;
    }
    if (a->len > SIZE_MAX / sizeof(uint32_t)) {
        die_fatal("bi_to_str_alloc scratch size overflow");
    }
    uint32_t *cur = (uint32_t *)malloc(a->len * sizeof(uint32_t));
    if (!cur) {
        die_fatal("bi_to_str_alloc scratch OOM");
    }
    memcpy(cur, a->d, a->len * sizeof(uint32_t));
    size_t cur_len = a->len;
    if (a->len > (SIZE_MAX - 2u) / 2u) {
        free(cur);
        die_fatal("bi_to_str_alloc chunk capacity overflow");
    }
    size_t max_chunks = a->len * 2u + 2u;
    if (max_chunks > SIZE_MAX / sizeof(uint32_t)) {
        free(cur);
        die_fatal("bi_to_str_alloc chunk allocation overflow");
    }
    uint32_t *chunks = (uint32_t *)malloc(max_chunks * sizeof(uint32_t));
    if (!chunks) {
        free(cur);
        die_fatal("bi_to_str_alloc chunks OOM");
    }
    size_t nchunks = 0;
    while (cur_len > 0) {
        uint64_t rem = 0;
        for (size_t i = cur_len; i > 0; --i) {
            uint64_t val = (rem << 32) | (uint64_t)cur[i - 1];
            cur[i - 1] = (uint32_t)(val / UINT64_C(1000000000));
            rem = val % UINT64_C(1000000000);
        }
        while (cur_len > 0 && cur[cur_len - 1] == 0u) {
            cur_len--;
        }
        if (nchunks >= max_chunks) {
            free(chunks);
            free(cur);
            die_fatal("bi_to_str_alloc chunk overflow");
        }
        chunks[nchunks++] = (uint32_t)rem;
    }
    free(cur);
    if (nchunks > (SIZE_MAX - 4u) / 9u) {
        free(chunks);
        die_fatal("bi_to_str_alloc string capacity overflow");
    }
    size_t cap = nchunks * 9u + 4u;
    char *buf = (char *)malloc(cap);
    if (!buf) {
        free(chunks);
        die_fatal("bi_to_str_alloc output OOM");
    }
    size_t pos = 0;
    if (a->neg) {
        buf[pos++] = '-';
    }
    int w = snprintf(buf + pos, cap - pos, "%" PRIu32, chunks[nchunks - 1]);
    if (w < 0 || (size_t)w >= cap - pos) {
        free(buf);
        free(chunks);
        die_fatal("bi_to_str_alloc format overflow");
    }
    pos += (size_t)w;
    for (size_t i = nchunks - 1; i > 0; --i) {
        w = snprintf(buf + pos, cap - pos, "%09" PRIu32, chunks[i - 1]);
        if (w < 0 || (size_t)w >= cap - pos) {
            free(buf);
            free(chunks);
            die_fatal("bi_to_str_alloc format overflow");
        }
        pos += (size_t)w;
    }
    free(chunks);
    return buf;
}

static Rat rat_norm(BigInt n, BigInt d) {
    if (bi_is_zero(&d)) {
        die_fatal("Rat zero denominator");
    }
    if (d.neg) {
        n = bi_neg(n);
        d = bi_neg(d);
    }
    Rat r;
    if (bi_is_zero(&n)) {
        r.num = bi_zero();
        r.den = bi_from_i64(1);
        return r;
    }
    BigInt g = bi_gcd_abs(n, d);
    BigInt one = bi_from_i64(1);
    if (bi_cmp_abs(&g, &one) > 0) {
        BigInt qn, qd;
        bi_divmod_abs(&n, &g, &qn, NULL);
        bi_divmod_abs(&d, &g, &qd, NULL);
        if (qn.len != 0) {
            qn.neg = n.neg;
        }
        r.num = qn;
        r.den = qd;
    } else {
        r.num = n;
        r.den = d;
    }
    return r;
}

static Rat r_i64(int64_t n) {
    Rat r;
    r.num = bi_from_i64(n);
    r.den = bi_from_i64(1);
    return r;
}

static Rat r_frac(int64_t n, int64_t d) {
    return rat_norm(bi_from_i64(n), bi_from_i64(d));
}

static Rat r_neg(Rat a) {
    a.num = bi_neg(a.num);
    return a;
}

static Rat r_add(Rat a, Rat b) {
    BigInt t1 = bi_mul(&a.num, &b.den);
    BigInt t2 = bi_mul(&b.num, &a.den);
    BigInt n = bi_add(&t1, &t2);
    BigInt d = bi_mul(&a.den, &b.den);
    return rat_norm(n, d);
}

static Rat r_sub(Rat a, Rat b) {
    BigInt t1 = bi_mul(&a.num, &b.den);
    BigInt t2 = bi_mul(&b.num, &a.den);
    BigInt n = bi_sub(&t1, &t2);
    BigInt d = bi_mul(&a.den, &b.den);
    return rat_norm(n, d);
}

static Rat r_mul(Rat a, Rat b) {
    BigInt n = bi_mul(&a.num, &b.num);
    BigInt d = bi_mul(&a.den, &b.den);
    return rat_norm(n, d);
}

static Rat r_div(Rat a, Rat b, bool *ok) {
    if (bi_is_zero(&b.num)) {
        *ok = false;
        return r_i64(0);
    }
    BigInt n = bi_mul(&a.num, &b.den);
    BigInt d = bi_mul(&a.den, &b.num);
    return rat_norm(n, d);
}

static int r_cmp(Rat a, Rat b) {
    BigInt lhs = bi_mul(&a.num, &b.den);
    BigInt rhs = bi_mul(&b.num, &a.den);
    return bi_cmp(&lhs, &rhs);
}

static bool r_eq(Rat a, Rat b) {
    return r_cmp(a, b) == 0;
}

static bool r_is_zero(Rat a) {
    return bi_is_zero(&a.num);
}

static bool verify_arbitrary_precision(void) {
    BiMark mk = bi_arena_mark();
    BigInt one = bi_from_i64(1);
    BigInt p300 = bi_pow2(300u);
    BigInt p301 = bi_pow2(301u);
    BigInt q = bi_add(&p301, &one);
    Rat x = rat_norm(p300, q);
    Rat diff = r_sub(x, x);
    Rat sum = r_add(x, x);
    Rat exp_sum = rat_norm(p301, q);
    BigInt a_plus = bi_add(&p300, &one);
    BigInt a_minus = bi_sub(&p300, &one);
    BigInt prod = bi_mul(&a_plus, &a_minus);
    BigInt p600 = bi_pow2(600u);
    BigInt exp_prod = bi_sub(&p600, &one);
    bool ok = r_is_zero(diff) && r_eq(sum, exp_sum) && (bi_cmp(&prod, &exp_prod) == 0);
    bi_arena_rewind(mk);
    return ok;
}

/* ============================================================================
 * 2. Small Rational Matrix & Vector Primitives (Max 6x6)
 * ============================================================================ */

#define MAXN 6

typedef struct {
    int rows;
    int cols;
    Rat m[MAXN][MAXN];
} Mat;

typedef struct {
    int n;
    Rat v[MAXN];
} Vec;

static Mat mat_zero(int r, int c) {
    Mat a;
    a.rows = r;
    a.cols = c;
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < c; ++j) {
            a.m[i][j] = r_i64(0);
        }
    }
    return a;
}

static Mat mat_eye(int n) {
    Mat a = mat_zero(n, n);
    for (int i = 0; i < n; ++i) {
        a.m[i][i] = r_i64(1);
    }
    return a;
}

static Mat mat_transpose(const Mat *a) {
    Mat t = mat_zero(a->cols, a->rows);
    for (int i = 0; i < a->rows; ++i) {
        for (int j = 0; j < a->cols; ++j) {
            t.m[j][i] = a->m[i][j];
        }
    }
    return t;
}

static Mat mat_add(const Mat *a, const Mat *b) {
    Mat out = mat_zero(a->rows, a->cols);
    for (int i = 0; i < a->rows; ++i) {
        for (int j = 0; j < a->cols; ++j) {
            out.m[i][j] = r_add(a->m[i][j], b->m[i][j]);
        }
    }
    return out;
}

static Mat mat_sub(const Mat *a, const Mat *b) {
    Mat out = mat_zero(a->rows, a->cols);
    for (int i = 0; i < a->rows; ++i) {
        for (int j = 0; j < a->cols; ++j) {
            out.m[i][j] = r_sub(a->m[i][j], b->m[i][j]);
        }
    }
    return out;
}

static Mat mat_scale(Rat s, const Mat *a) {
    Mat out = mat_zero(a->rows, a->cols);
    for (int i = 0; i < a->rows; ++i) {
        for (int j = 0; j < a->cols; ++j) {
            out.m[i][j] = r_mul(s, a->m[i][j]);
        }
    }
    return out;
}

static Mat mat_mul(const Mat *a, const Mat *b) {
    Mat out = mat_zero(a->rows, b->cols);
    for (int i = 0; i < a->rows; ++i) {
        for (int j = 0; j < b->cols; ++j) {
            Rat acc = r_i64(0);
            for (int k = 0; k < a->cols; ++k) {
                acc = r_add(acc, r_mul(a->m[i][k], b->m[k][j]));
            }
            out.m[i][j] = acc;
        }
    }
    return out;
}

static Vec mat_vec(const Mat *a, const Vec *v) {
    Vec out;
    out.n = a->rows;
    for (int i = 0; i < a->rows; ++i) {
        Rat acc = r_i64(0);
        for (int j = 0; j < a->cols; ++j) {
            acc = r_add(acc, r_mul(a->m[i][j], v->v[j]));
        }
        out.v[i] = acc;
    }
    return out;
}

static Rat vec_dot(const Vec *u, const Vec *v) {
    Rat acc = r_i64(0);
    for (int i = 0; i < u->n; ++i) {
        acc = r_add(acc, r_mul(u->v[i], v->v[i]));
    }
    return acc;
}

static Rat vec_norm_sq(const Vec *u) {
    return vec_dot(u, u);
}

static Rat mat_trace(const Mat *a) {
    Rat acc = r_i64(0);
    for (int i = 0; i < a->rows; ++i) {
        acc = r_add(acc, a->m[i][i]);
    }
    return acc;
}

static Rat mat_frob_sq(const Mat *a) {
    Rat acc = r_i64(0);
    for (int i = 0; i < a->rows; ++i) {
        for (int j = 0; j < a->cols; ++j) {
            acc = r_add(acc, r_mul(a->m[i][j], a->m[i][j]));
        }
    }
    return acc;
}

static bool mat_eq(const Mat *a, const Mat *b) {
    if (a->rows != b->rows || a->cols != b->cols) {
        return false;
    }
    for (int i = 0; i < a->rows; ++i) {
        for (int j = 0; j < a->cols; ++j) {
            if (!r_eq(a->m[i][j], b->m[i][j])) {
                return false;
            }
        }
    }
    return true;
}

static bool mat_is_sym(const Mat *a) {
    for (int i = 0; i < a->rows; ++i) {
        for (int j = i + 1; j < a->cols; ++j) {
            if (!r_eq(a->m[i][j], a->m[j][i])) {
                return false;
            }
        }
    }
    return true;
}

static Mat mat_inv_gj(const Mat *a, bool *ok) {
    int n = a->rows;
    Rat aug[MAXN][2 * MAXN];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            aug[i][j] = a->m[i][j];
            aug[i][n + j] = r_i64(i == j ? 1 : 0);
        }
    }
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int r = col; r < n; ++r) {
            if (!r_is_zero(aug[r][col])) {
                piv = r;
                break;
            }
        }
        if (piv < 0) {
            *ok = false;
            return mat_zero(n, n);
        }
        if (piv != col) {
            for (int j = 0; j < 2 * n; ++j) {
                Rat tmp = aug[col][j];
                aug[col][j] = aug[piv][j];
                aug[piv][j] = tmp;
            }
        }
        Rat pv = aug[col][col];
        for (int j = 0; j < 2 * n; ++j) {
            aug[col][j] = r_div(aug[col][j], pv, ok);
            if (!*ok) {
                return mat_zero(n, n);
            }
        }
        for (int r = 0; r < n; ++r) {
            if (r != col && !r_is_zero(aug[r][col])) {
                Rat fac = aug[r][col];
                for (int j = 0; j < 2 * n; ++j) {
                    aug[r][j] = r_sub(aug[r][j], r_mul(fac, aug[col][j]));
                }
            }
        }
    }
    Mat inv = mat_zero(n, n);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            inv.m[i][j] = aug[i][n + j];
        }
    }
    return inv;
}

static Rat det2(const Mat *m) {
    return r_sub(r_mul(m->m[0][0], m->m[1][1]), r_mul(m->m[0][1], m->m[1][0]));
}

static Rat det3(const Mat *m) {
    Rat t0 = r_mul(m->m[0][0], r_sub(r_mul(m->m[1][1], m->m[2][2]), r_mul(m->m[1][2], m->m[2][1])));
    Rat t1 = r_mul(m->m[0][1], r_sub(r_mul(m->m[1][0], m->m[2][2]), r_mul(m->m[1][2], m->m[2][0])));
    Rat t2 = r_mul(m->m[0][2], r_sub(r_mul(m->m[1][0], m->m[2][1]), r_mul(m->m[1][1], m->m[2][0])));
    return r_add(r_sub(t0, t1), t2);
}

static Mat submat3(const Mat *m, int skip_r, int skip_c) {
    Mat sub = mat_zero(3, 3);
    int rr = 0;
    for (int r = 0; r < 4; ++r) {
        if (r == skip_r) {
            continue;
        }
        int cc = 0;
        for (int c = 0; c < 4; ++c) {
            if (c == skip_c) {
                continue;
            }
            sub.m[rr][cc++] = m->m[r][c];
        }
        rr++;
    }
    return sub;
}

static Rat det4(const Mat *m) {
    Rat acc = r_i64(0);
    for (int c = 0; c < 4; ++c) {
        Mat sub = submat3(m, 0, c);
        Rat term = r_mul(m->m[0][c], det3(&sub));
        if (c % 2 == 0) {
            acc = r_add(acc, term);
        } else {
            acc = r_sub(acc, term);
        }
    }
    return acc;
}

static Mat empirical_cov(const Vec *vecs, const Rat *wts, int n_pts, int d) {
    Mat s = mat_zero(d, d);
    for (int k = 0; k < n_pts; ++k) {
        for (int i = 0; i < d; ++i) {
            for (int j = 0; j < d; ++j) {
                Rat term = r_mul(wts[k], r_mul(vecs[k].v[i], vecs[k].v[j]));
                s.m[i][j] = r_add(s.m[i][j], term);
            }
        }
    }
    return s;
}

/* ============================================================================
 * 3. Faddeev-LeVerrier d=3 and d=4 Exact Engines
 * ============================================================================ */

static void faddeev3(const Mat *s, Rat lam, int mid,
                     Rat e_out[3], Mat b_out[3], Rat *d_out, Mat *r_out) {
    Mat eye = mat_eye(3);
    Rat s01_diag = r_add(s->m[0][0], s->m[1][1]);
    Rat e1 = (mid == 23) ? r_sub(s01_diag, s->m[2][2]) : r_add(s01_diag, s->m[2][2]);
    Rat minor01 = (mid == 24)
        ? r_add(r_mul(s->m[0][0], s->m[1][1]), r_mul(s->m[0][1], s->m[1][0]))
        : r_sub(r_mul(s->m[0][0], s->m[1][1]), r_mul(s->m[0][1], s->m[1][0]));
    Rat e2 = r_add(
        r_add(
            minor01,
            r_sub(r_mul(s->m[0][0], s->m[2][2]), r_mul(s->m[0][2], s->m[2][0]))),
        r_sub(r_mul(s->m[1][1], s->m[2][2]), r_mul(s->m[1][2], s->m[2][1])));
    Rat c00 = r_mul(s->m[0][0], r_sub(r_mul(s->m[1][1], s->m[2][2]), r_mul(s->m[1][2], s->m[2][1])));
    Rat c01 = r_mul(s->m[0][1], r_sub(r_mul(s->m[1][0], s->m[2][2]), r_mul(s->m[1][2], s->m[2][0])));
    Rat c02 = r_mul(s->m[0][2], r_sub(r_mul(s->m[1][0], s->m[2][1]), r_mul(s->m[1][1], s->m[2][0])));
    Rat e3 = (mid == 25) ? r_add(r_add(c00, c01), c02) : r_add(r_sub(c00, c01), c02);

    Mat b0 = eye;
    Mat e1i = mat_scale(e1, &eye);
    Mat b1 = (mid == 26) ? mat_add(&e1i, s) : mat_sub(&e1i, s);
    Mat e2i = mat_scale(e2, &eye);
    Mat sb1 = mat_mul(s, &b1);
    Mat b2 = (mid == 27) ? mat_add(&e2i, &sb1) : mat_sub(&e2i, &sb1);

    Rat l2 = r_mul(lam, lam);
    Rat l3 = r_mul(l2, lam);
    Rat dp = r_add(r_add(r_i64(1), r_mul(lam, e1)), r_mul(l2, e2));
    if (mid != 28) dp = r_add(dp, r_mul(l3, e3));

    Mat lb1 = mat_scale(lam, &b1);
    Mat l2b2 = mat_scale(l2, &b2);
    Mat rm = mat_add(&b0, &lb1);
    if (mid != 29) rm = mat_add(&rm, &l2b2);

    e_out[0] = e1; e_out[1] = e2; e_out[2] = e3;
    b_out[0] = b0; b_out[1] = b1; b_out[2] = b2;
    *d_out = dp;
    *r_out = rm;
}

static void faddeev4(const Mat *s, Rat lam, int mid,
                     Rat e_out[4], Mat b_out[4], Rat *d_out, Mat *r_out) {
    Mat eye = mat_eye(4);
    Rat tr012 = r_add(r_add(s->m[0][0], s->m[1][1]), s->m[2][2]);
    Rat e1 = (mid == 30) ? r_sub(tr012, s->m[3][3]) : r_add(tr012, s->m[3][3]);
    Rat e2 = r_i64(0);
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            Rat p1 = r_mul(s->m[i][i], s->m[j][j]);
            Rat p2 = r_mul(s->m[i][j], s->m[j][i]);
            Rat minor2 = (mid == 31 && i == 0 && j == 1) ? r_add(p1, p2) : r_sub(p1, p2);
            e2 = r_add(e2, minor2);
        }
    }
    Rat e3 = r_i64(0);
    for (int k = 0; k < 4; ++k) {
        Mat sub = submat3(s, k, k);
        Rat m3 = det3(&sub);
        if (mid == 32 && k == 3) {
            e3 = r_sub(e3, m3);
        } else {
            e3 = r_add(e3, m3);
        }
    }
    Rat e4 = r_i64(0);
    for (int c = 0; c < 4; ++c) {
        Mat sub = submat3(s, 0, c);
        Rat term = r_mul(s->m[0][c], det3(&sub));
        if ((c % 2 == 0) || (mid == 33 && c == 1)) {
            e4 = r_add(e4, term);
        } else {
            e4 = r_sub(e4, term);
        }
    }

    Mat b0 = eye;
    Mat e1i = mat_scale(e1, &eye);
    Mat b1 = (mid == 34) ? mat_add(&e1i, s) : mat_sub(&e1i, s);
    Mat e2i = mat_scale(e2, &eye);
    Mat sb1 = mat_mul(s, &b1);
    Mat b2 = (mid == 35) ? mat_add(&e2i, &sb1) : mat_sub(&e2i, &sb1);
    Mat e3i = mat_scale(e3, &eye);
    const Mat *b3_src = (mid == 37) ? &b1 : &b2;
    Mat sb2 = mat_mul(s, b3_src);
    Mat b3 = (mid == 36) ? mat_add(&e3i, &sb2) : mat_sub(&e3i, &sb2);

    Rat l2 = r_mul(lam, lam);
    Rat l3 = r_mul(l2, lam);
    Rat l4 = r_mul(l3, lam);
    Rat dp;
    if (mid == 38) {
        dp = r_add(r_add(r_i64(1), r_mul(lam, e1)), r_add(r_mul(l2, e2), r_mul(l3, e3)));
    } else if (mid == 39) {
        dp = r_add(r_sub(r_i64(1), r_mul(lam, e1)), r_add(r_mul(l2, e2), r_add(r_mul(l3, e3), r_mul(l4, e4))));
    } else {
        dp = r_add(r_add(r_i64(1), r_mul(lam, e1)), r_add(r_mul(l2, e2), r_add(r_mul(l3, e3), r_mul(l4, e4))));
    }

    Mat lb1 = mat_scale(lam, &b1);
    Mat l2b2 = mat_scale(l2, &b2);
    Mat t01 = mat_add(&b0, &lb1);
    Mat rm;
    if (mid == 40) {
        rm = mat_add(&t01, &l2b2);
    } else {
        Mat l3b3 = mat_scale((mid == 41) ? l2 : l3, &b3);
        Mat t23 = mat_add(&l2b2, &l3b3);
        rm = mat_add(&t01, &t23);
    }

    e_out[0] = e1; e_out[1] = e2; e_out[2] = e3; e_out[3] = e4;
    b_out[0] = b0; b_out[1] = b1; b_out[2] = b2; b_out[3] = b3;
    *d_out = dp;
    *r_out = rm;
}

/* ============================================================================
 * 4. Shared Certificate Output Structures
 * ============================================================================ */

typedef struct {
    Rat det_2x2;
    Rat wt_loss_opt;
    Rat wt_loss_pert;
    Rat wt_excess;
    Rat amgm_ceil;
    Rat amgm_dist_mu2;
    Rat pt_det_dual;
    Rat pt_det_primal;
} F1Out;

typedef struct {
    Rat d3_e[3];
    Rat d3_det;
    Rat d3_deff;
    Rat d4_e[4];
    Rat d4_det;
    Rat d4_deff;
    Rat d4_wt_tr;
    Rat d4_rk2_det;
    Rat d4_rk2_deff;
} F2Out;

typedef struct {
    Rat lev1[6];
    Rat lev3[6];
    Rat deff1;
    Rat deff3;
    Rat two_x_lx;
    Rat m_unif;
    Rat m_foster;
    Rat m_skew;
    Rat var_gap;
    Rat var_gap_lam3;
    Rat unif_spike;
    Rat iso_gap;
    Rat iso_gap_lam3;
} F3Out;

typedef struct {
    int clean_flips;
    int clean_retractions;
    int chatter_single_flips;
    int chatter_schmitt_flips;
    Rat chatter_reduction;
    int dwell_min;
    int dwell_flips;
    int dwell_retractions;
    Rat dwell_final_q[4];
} F4Out;

static void load_s3_dataset(Vec u4[6], Rat w4[6]) {
    static const int64_t ui[6][4] = {
        {3, 0, 0, 0},
        {2, 2, 1, 0},
        {2, -2, 1, 0},
        {2, 1, -2, 0},
        {1, 2, 0, 2},
        {0, 0, 0, 3},
    };
    static const int64_t wi[6] = {2, 2, 1, 1, 1, 1};
    for (int i = 0; i < 6; ++i) {
        u4[i].n = 4;
        for (int j = 0; j < 4; ++j) {
            u4[i].v[j] = r_i64(ui[i][j]);
        }
        w4[i] = r_i64(wi[i]);
    }
}

/* ============================================================================
 * 5. Family 1 Verification (Mutants 1..22)
 * ============================================================================ */

static Rat wt_loss_2x2(const Mat *w_cand, const Mat *w_mat, const Mat *s, Rat lam, Rat gamma, int mid) {
    Mat dw = mat_sub(w_cand, w_mat);
    Mat dws = mat_mul(&dw, s);
    Mat dwt = mat_transpose(&dw);
    Mat prod = mat_mul(&dws, &dwt);
    Rat tr_w = mat_trace(&prod);
    Rat t1 = (mid == 11) ? tr_w : r_mul(lam, tr_w);
    Mat gw = (mid == 13) ? *w_mat : mat_scale(gamma, w_mat);
    Mat dg = mat_sub(w_cand, &gw);
    Rat t2 = mat_frob_sq(&dg);
    return (mid == 12) ? r_sub(t1, t2) : r_add(t1, t2);
}

static bool verify_family1(int mid, F1Out *out) {
    bool ok = true;
    Mat s = mat_zero(2, 2);
    s.m[0][0] = r_i64(5); s.m[0][1] = r_i64(2);
    s.m[1][0] = r_i64(2); s.m[1][1] = r_i64(2);
    Mat w_mat = mat_zero(2, 2);
    w_mat.m[0][0] = r_i64(3); w_mat.m[0][1] = r_i64(-1);
    w_mat.m[1][0] = r_i64(2); w_mat.m[1][1] = r_i64(4);
    Mat delta = mat_zero(2, 2);
    delta.m[0][0] = r_i64(1); delta.m[0][1] = r_i64(-2);
    delta.m[1][0] = r_i64(0); delta.m[1][1] = r_i64(1);

    Rat a = r_frac(1, 2);
    Rat lam;
    if (mid == 1) {
        lam = r_mul(r_i64(1), a);
    } else if (mid == 2) {
        lam = r_div(r_i64(-1), a, &ok);
    } else {
        lam = r_div(r_i64(1), a, &ok);
    }
    Rat gamma = r_frac(1, 3);

    if (!ok || r_cmp(a, r_i64(0)) <= 0 || r_cmp(lam, r_i64(0)) <= 0) return false;
    if (!r_eq(r_mul(a, lam), r_i64(1)) || !mat_is_sym(&s)) return false;

    Mat eye2 = mat_eye(2);
    Mat ae = mat_scale(a, &eye2);
    Mat h_plus_a = (mid == 3) ? mat_sub(&s, &ae) : mat_add(&s, &ae);
    Mat ls = mat_scale(lam, &s);
    Mat i_plus_ls = mat_add(&eye2, &ls);
    Mat inv_ha = mat_inv_gj(&h_plus_a, &ok);
    Mat inv_ils = mat_inv_gj(&i_plus_ls, &ok);
    if (!ok) return false;

    Mat rhs_res = (mid == 4)
        ? inv_ils
        : mat_scale((mid == 5) ? r_neg(lam) : lam, &inv_ils);
    if (!mat_eq(&inv_ha, &rhs_res)) return false;

    Rat one_m_g = (mid == 6) ? r_add(r_i64(1), gamma) : r_sub(r_i64(1), gamma);
    Mat sc_ha = mat_scale(r_mul(one_m_g, a), &inv_ha);
    Mat f_ha = mat_sub(&eye2, &sc_ha);
    Mat w_wt_ha = mat_mul(&w_mat, &f_ha);

    Mat sc_ls = mat_scale(one_m_g, &inv_ils);
    Mat f_ls = (mid == 7) ? mat_add(&eye2, &sc_ls) : mat_sub(&eye2, &sc_ls);
    Mat w_wt_ls = mat_mul(&w_mat, &f_ls);

    Mat ge = mat_scale(gamma, &eye2);
    Mat s_inv = mat_mul(&s, &inv_ils);
    Mat sc_alt = mat_scale(r_mul(one_m_g, lam), &s_inv);
    Mat f_alt = (mid == 8) ? mat_sub(&ge, &sc_alt) : mat_add(&ge, &sc_alt);
    Mat w_wt_alt = mat_mul(&w_mat, &f_alt);
    if (!mat_eq(&w_wt_ha, &w_wt_ls) || !mat_eq(&w_wt_ls, &w_wt_alt)) return false;

    Mat norm_lhs = (mid == 10) ? mat_mul(&i_plus_ls, &w_wt_ls) : mat_mul(&w_wt_ls, &i_plus_ls);
    Mat rhs_in = (mid == 9) ? mat_add(&eye2, &ls) : mat_add(&ge, &ls);
    Mat norm_rhs = mat_mul(&w_mat, &rhs_in);
    if (!mat_eq(&norm_lhs, &norm_rhs)) return false;

    Rat loss_opt = wt_loss_2x2(&w_wt_ls, &w_mat, &s, lam, gamma, mid);
    Mat w_pert = mat_add(&w_wt_ls, &delta);
    Rat loss_pert = wt_loss_2x2(&w_pert, &w_mat, &s, lam, gamma, mid);
    Rat excess = r_sub(loss_pert, loss_opt);

    Mat d_ils = mat_mul(&delta, &i_plus_ls);
    Mat dt = mat_transpose(&delta);
    Mat d_prod = mat_mul(&d_ils, &dt);
    Rat exp_exc = mat_trace(&d_prod);
    if (!r_eq(excess, exp_exc)) return false;
    if (r_cmp(excess, mat_frob_sq(&delta)) <= 0 || r_cmp(excess, r_i64(0)) <= 0) return false;

    Rat gam_am = r_frac(1, 3);
    Rat lam_am = r_i64(2);
    Rat a_am = r_frac(1, 2);
    Rat one_m_ga = r_sub(r_i64(1), gam_am);
    Rat ceil_am = r_div(r_mul(r_mul(one_m_ga, one_m_ga), a_am), r_i64(mid == 14 ? 8 : 4), &ok);
    if (!ok) return false;

    Rat mus[4] = {r_i64(0), a_am, r_i64(2), r_frac(1, 8)};
    Rat fs[4];
    Rat dists[4];
    for (int i = 0; i < 4; ++i) {
        Rat den = (mid == 16) ? r_add(r_i64(1), mus[i]) : r_add(r_i64(1), r_mul(lam_am, mus[i]));
        Rat df = r_div(one_m_ga, den, &ok);
        if (!ok) return false;
        fs[i] = (mid == 17) ? r_add(r_i64(1), df) : r_sub(r_i64(1), df);
        Rat d_term = r_sub(r_i64(1), fs[i]);
        dists[i] = (mid == 15) ? r_mul(mus[i], d_term) : r_mul(mus[i], r_mul(d_term, d_term));
    }
    if (!r_eq(dists[1], ceil_am)) return false;
    if (r_cmp(dists[2], ceil_am) >= 0 || r_cmp(dists[3], ceil_am) >= 0) return false;

    if (!r_eq(fs[0], gam_am)) return false;
    if (!(r_cmp(gam_am, fs[1]) < 0 && r_cmp(fs[1], fs[2]) < 0 && r_cmp(fs[2], r_i64(1)) < 0)) return false;

    /* Dreaming-Hopfield push-through (3x2) */
    Mat u_pt = mat_zero(3, 2);
    u_pt.m[0][0] = r_i64(2);  u_pt.m[0][1] = r_i64(1);
    u_pt.m[1][0] = r_i64(-1); u_pt.m[1][1] = r_i64(2);
    u_pt.m[2][0] = r_i64(1);  u_pt.m[2][1] = r_i64(-1);
    Mat u_pt_t = mat_transpose(&u_pt);
    Mat s_pt = mat_mul(&u_pt_t, &u_pt);
    Mat g_pt = mat_mul(&u_pt, &u_pt_t);
    Mat eye3 = mat_eye(3);
    Rat lam_pt = r_i64(2);

    Mat lg = mat_scale(lam_pt, &g_pt);
    Mat i_lg = mat_add(&eye3, &lg);
    Mat ls_pt = mat_scale(lam_pt, &s_pt);
    Mat i_ls_pt = mat_add(&eye2, &ls_pt);
    Mat pt_lhs = mat_mul(&i_lg, &u_pt);
    Mat rhs_mat_pt = (mid == 18) ? mat_sub(&eye2, &ls_pt) : i_ls_pt;
    Mat pt_rhs = mat_mul(&u_pt, &rhs_mat_pt);
    if (!mat_eq(&pt_lhs, &pt_rhs)) return false;

    Mat inv_g = mat_inv_gj(&i_lg, &ok);
    Mat inv_s = mat_inv_gj(&i_ls_pt, &ok);
    if (!ok) return false;
    Mat inter_lhs;
    if (mid == 20) {
        Mat two_u = mat_scale(r_i64(2), &u_pt);
        inter_lhs = mat_mul(&inv_g, &two_u);
    } else {
        inter_lhs = mat_mul(&inv_g, &u_pt);
    }
    Mat inter_rhs;
    if (mid == 19) {
        Mat lam_u = mat_scale(lam_pt, &u_pt);
        inter_rhs = mat_mul(&lam_u, &inv_s);
    } else {
        inter_rhs = mat_mul(&u_pt, &inv_s);
    }
    if (!mat_eq(&inter_lhs, &inter_rhs)) return false;

    Rat t_sc = r_i64(3);
    Mat ut_ig = mat_mul(&u_pt_t, &inv_g);
    Mat ut_ig_u;
    if (mid == 22) {
        Mat two_u = mat_scale(r_i64(2), &u_pt);
        ut_ig_u = mat_mul(&ut_ig, &two_u);
    } else {
        ut_ig_u = mat_mul(&ut_ig, &u_pt);
    }
    Mat dream_dual = mat_scale(r_add(r_i64(1), t_sc), &ut_ig_u);
    Mat is_s = mat_mul(&inv_s, &s_pt);
    Mat dream_prim = mat_scale((mid == 21) ? t_sc : r_add(r_i64(1), t_sc), &is_s);
    if (!mat_eq(&dream_dual, &dream_prim)) return false;

    if (out) {
        out->det_2x2 = det2(&i_plus_ls);
        out->wt_loss_opt = loss_opt;
        out->wt_loss_pert = loss_pert;
        out->wt_excess = excess;
        out->amgm_ceil = ceil_am;
        out->amgm_dist_mu2 = dists[2];
        out->pt_det_dual = det3(&i_lg);
        out->pt_det_primal = det2(&i_ls_pt);
    }
    return true;
}

/* ============================================================================
 * 6. Family 2 Verification (Mutants 23..46)
 * ============================================================================ */

static bool verify_family2(int mid, F2Out *out) {
    bool ok = true;
    /* d=3 witness */
    static const int64_t u3i[4][3] = {{2,1,0},{0,2,1},{1,-1,2},{1,1,1}};
    static const int64_t w3i[4] = {1,2,1,1};
    Vec u3[4];
    Rat w3w[4];
    for (int i = 0; i < 4; ++i) {
        u3[i].n = 3;
        for (int j = 0; j < 3; ++j) u3[i].v[j] = r_i64(u3i[i][j]);
        w3w[i] = r_i64(w3i[i]);
    }
    Mat s3 = empirical_cov(u3, w3w, 4, 3);
    Mat w3 = mat_zero(3, 3);
    static const int64_t w3m[3][3] = {{1,2,-1},{3,0,2},{-1,1,4}};
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) w3.m[i][j] = r_i64(w3m[i][j]);
    Rat lam3 = r_i64(2);
    Rat gam3 = r_frac(1, 3);

    Rat e3[3], d3_poly;
    Mat b3[3], r3_mat;
    faddeev3(&s3, lam3, mid, e3, b3, &d3_poly, &r3_mat);
    Mat eye3 = mat_eye(3);
    Mat l3s3 = mat_scale(lam3, &s3);
    Mat i_l3s3 = mat_add(&eye3, &l3s3);
    Rat d3_det = det3(&i_l3s3);
    if (!r_eq(d3_poly, d3_det) || r_cmp(d3_poly, r_i64(0)) <= 0) return false;

    for (int p = 0; p < 3; ++p) {
        Mat sb = mat_mul(&s3, &b3[p]);
        if (!r_eq(mat_trace(&sb), r_mul(r_i64(p + 1), e3[p]))) return false;
    }
    Mat d3i = mat_scale(d3_poly, &eye3);
    Mat l3_chk = mat_mul(&i_l3s3, &r3_mat);
    Mat r3_chk = mat_mul(&r3_mat, &i_l3s3);
    if (!mat_eq(&l3_chk, &d3i) || !mat_eq(&r3_chk, &d3i)) return false;

    Mat inv3_gj = mat_inv_gj(&i_l3s3, &ok);
    if (!ok) return false;
    Rat inv_d3 = r_div(r_i64(1), d3_poly, &ok);
    Mat inv3_fl = mat_scale(inv_d3, &r3_mat);
    if (!mat_eq(&inv3_fl, &inv3_gj)) return false;

    Rat omg3 = r_sub(r_i64(1), gam3);
    Mat t_fl3 = mat_scale(omg3, &inv3_fl);
    Mat f_fl3 = (mid == 42) ? mat_add(&eye3, &t_fl3) : mat_sub(&eye3, &t_fl3);
    Mat wt3_fl = mat_mul(&w3, &f_fl3);
    Mat t_gj3 = mat_scale(omg3, &inv3_gj);
    Mat f_gj3 = mat_sub(&eye3, &t_gj3);
    Mat wt3_gj = mat_mul(&w3, &f_gj3);
    if (!mat_eq(&wt3_fl, &wt3_gj)) return false;
    Mat wt3_nl = mat_mul(&wt3_fl, &i_l3s3);
    Mat ge3 = mat_scale(gam3, &eye3);
    Mat rhs_in3 = mat_add(&ge3, &l3s3);
    Mat wt3_nr = mat_mul(&w3, &rhs_in3);
    if (!mat_eq(&wt3_nl, &wt3_nr)) return false;

    Rat deff3_num = r_sub(r_mul(r_i64(3), d3_poly), mat_trace(&r3_mat));
    Rat l3_2 = r_mul(lam3, lam3);
    Rat l3_3 = r_mul(l3_2, lam3);
    Rat c2_3 = (mid == 46) ? r_i64(1) : r_i64(2);
    Rat deff3_poly = r_add(r_add(r_mul(lam3, e3[0]), r_mul(c2_3, r_mul(l3_2, e3[1]))),
                           r_mul(r_i64(3), r_mul(l3_3, e3[2])));
    if (!r_eq(deff3_num, deff3_poly)) return false;

    /* d=4 S^3 empirical witness */
    Vec u4[6];
    Rat w4w[6];
    load_s3_dataset(u4, w4w);
    for (int i = 0; i < 6; ++i) {
        if (!r_eq(vec_norm_sq(&u4[i]), r_i64(9))) return false;
    }
    Mat s4 = empirical_cov(u4, w4w, 6, 4);
    if (!mat_is_sym(&s4)) return false;
    Mat w4 = mat_zero(4, 4);
    static const int64_t w4m[4][4] = {
        {2, -1, 1, 0},
        {0, 3, -2, 1},
        {1, 1, 2, -1},
        {-1, 0, 1, 3},
    };
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) w4.m[i][j] = r_i64(w4m[i][j]);
    Rat lam4 = r_i64(2);
    Rat gam4 = r_frac(1, 4);

    Rat e4[4], d4_poly;
    Mat b4[4], r4_mat;
    faddeev4(&s4, lam4, mid, e4, b4, &d4_poly, &r4_mat);
    Mat eye4 = mat_eye(4);
    Mat l4s4 = mat_scale(lam4, &s4);
    Mat i_l4s4 = mat_add(&eye4, &l4s4);
    Rat d4_det = det4(&i_l4s4);
    if (!r_eq(d4_poly, d4_det) || r_cmp(d4_poly, r_i64(0)) <= 0) return false;
    for (int p = 0; p < 4; ++p) {
        if (r_cmp(e4[p], r_i64(0)) <= 0) return false;
        Mat sb = mat_mul(&s4, &b4[p]);
        if (!r_eq(mat_trace(&sb), r_mul(r_i64(p + 1), e4[p]))) return false;
    }

    /* 4x4 Cayley-Hamilton */
    Mat ch_l = mat_mul(&s4, &b4[3]);
    Mat ch_r = mat_mul(&b4[3], &s4);
    Mat ch_rhs = mat_scale((mid == 43) ? r_neg(e4[3]) : e4[3], &eye4);
    if (!mat_eq(&ch_l, &ch_rhs) || !mat_eq(&ch_r, &ch_rhs)) return false;

    /* Left & right Faddeev generating identities + symmetry */
    Mat d4i = mat_scale(d4_poly, &eye4);
    Mat l4_chk = mat_mul(&i_l4s4, &r4_mat);
    Mat r4_chk = mat_mul(&r4_mat, &i_l4s4);
    if (!mat_eq(&l4_chk, &d4i) || !mat_eq(&r4_chk, &d4i)) return false;
    if (!mat_is_sym(&b4[1]) || !mat_is_sym(&b4[2]) || !mat_is_sym(&b4[3]) || !mat_is_sym(&r4_mat)) return false;

    Mat inv4_gj = mat_inv_gj(&i_l4s4, &ok);
    if (!ok) return false;
    Rat inv_d4 = r_div(r_i64(1), d4_poly, &ok);
    Mat inv4_fl = mat_scale(inv_d4, &r4_mat);
    if (!mat_eq(&inv4_fl, &inv4_gj)) return false;

    Rat l4_2 = r_mul(lam4, lam4);
    Rat l4_3 = r_mul(l4_2, lam4);
    Rat l4_4 = r_mul(l4_3, lam4);
    for (int i = 0; i < 6; ++i) {
        Vec ru = mat_vec(&r4_mat, &u4[i]);
        Rat ql = vec_dot(&u4[i], &ru);
        Vec v0 = mat_vec(&b4[0], &u4[i]);
        Vec v1 = mat_vec(&b4[1], &u4[i]);
        Vec v2 = mat_vec(&b4[2], &u4[i]);
        Vec v3 = mat_vec(&b4[3], &u4[i]);
        Rat qr = r_add(
            r_add(vec_dot(&u4[i], &v0), r_mul(lam4, vec_dot(&u4[i], &v1))),
            r_add(r_mul(l4_2, vec_dot(&u4[i], &v2)), r_mul(l4_3, vec_dot(&u4[i], &v3))));
        if (!r_eq(ql, qr) || r_cmp(ql, r_i64(0)) <= 0) return false;
    }

    Rat deff4_num = r_sub(r_mul(r_i64(4), d4_poly), mat_trace(&r4_mat));
    Rat c4_4 = (mid == 44) ? r_i64(3) : r_i64(4);
    Rat deff4_poly = r_add(
        r_add(r_mul(lam4, e4[0]), r_mul(r_i64(2), r_mul(l4_2, e4[1]))),
        r_add(r_mul(r_i64(3), r_mul(l4_3, e4[2])), r_mul(c4_4, r_mul(l4_4, e4[3]))));
    if (!r_eq(deff4_num, deff4_poly)) return false;

    Rat omg4 = (mid == 45) ? r_add(r_i64(1), gam4) : r_sub(r_i64(1), gam4);
    Mat t_fl4 = mat_scale(omg4, &inv4_fl);
    Mat f_fl4 = mat_sub(&eye4, &t_fl4);
    Mat wt4_fl = mat_mul(&w4, &f_fl4);
    Mat t_gj4 = mat_scale(r_sub(r_i64(1), gam4), &inv4_gj);
    Mat f_gj4 = mat_sub(&eye4, &t_gj4);
    Mat wt4_gj = mat_mul(&w4, &f_gj4);
    if (!mat_eq(&wt4_fl, &wt4_gj)) return false;

    Mat wt4_nl = mat_mul(&wt4_fl, &i_l4s4);
    Mat ge4 = mat_scale(gam4, &eye4);
    Mat rhs_in4 = mat_add(&ge4, &l4s4);
    Mat wt4_nr = mat_mul(&w4, &rhs_in4);
    if (!mat_eq(&wt4_nl, &wt4_nr)) return false;

    /* Rank-2 deficient witness */
    Vec vrk[2];
    vrk[0].n = 4; vrk[0].v[0] = r_i64(2); vrk[0].v[1] = r_i64(1); vrk[0].v[2] = r_i64(0); vrk[0].v[3] = r_i64(1);
    vrk[1].n = 4; vrk[1].v[0] = r_i64(0); vrk[1].v[1] = r_i64(1); vrk[1].v[2] = r_i64(2); vrk[1].v[3] = r_i64(-1);
    Rat wrk[2] = {r_i64(1), r_i64(1)};
    Mat srk = empirical_cov(vrk, wrk, 2, 4);
    Rat erk[4], drk;
    Mat brk[4], rrk;
    faddeev4(&srk, r_i64(2), 0, erk, brk, &drk, &rrk);
    if (!r_is_zero(erk[2]) || !r_is_zero(erk[3])) return false;
    Rat deff_rk = r_div(r_sub(r_mul(r_i64(4), drk), mat_trace(&rrk)), drk, &ok);
    if (!ok || r_cmp(deff_rk, r_i64(0)) <= 0 || r_cmp(deff_rk, r_i64(2)) >= 0) return false;

    if (out) {
        for (int i = 0; i < 3; ++i) out->d3_e[i] = e3[i];
        out->d3_det = d3_poly;
        out->d3_deff = r_div(deff3_num, d3_poly, &ok);
        for (int i = 0; i < 4; ++i) out->d4_e[i] = e4[i];
        out->d4_det = d4_poly;
        out->d4_deff = r_div(deff4_num, d4_poly, &ok);
        out->d4_wt_tr = mat_trace(&wt4_fl);
        out->d4_rk2_det = drk;
        out->d4_rk2_deff = deff_rk;
    }
    return ok;
}

/* ============================================================================
 * 7. Family 3 Verification (Mutants 47..68)
 * ============================================================================ */

static void compute_leverages_4(const Mat *inv_m, Rat lam, const Vec u4[6], const Rat w4w[6],
                                int mid, Rat lev_out[6], Rat dtn_out[6]) {
    for (int i = 0; i < 6; ++i) {
        Vec z = mat_vec(inv_m, &u4[i]);
        dtn_out[i] = vec_dot(&u4[i], &z);
        Rat v;
        if (mid == 49 && i == 0) {
            v = r_mul(lam, dtn_out[i]);
        } else if (mid == 50 && i == 1) {
            v = r_mul(w4w[i], dtn_out[i]);
        } else if (mid == 51 && i == 2) {
            v = r_mul(r_add(lam, w4w[i]), dtn_out[i]);
        } else if (mid == 52 && i == 3) {
            v = r_mul(lam, r_add(w4w[i], dtn_out[i]));
        } else {
            v = r_mul(lam, r_mul(w4w[i], dtn_out[i]));
        }
        lev_out[i] = v;
    }
}

static bool verify_family3(int mid, F3Out *out) {
    bool ok = true;
    Vec u4[6];
    Rat w4w[6];
    load_s3_dataset(u4, w4w);
    Mat s4 = empirical_cov(u4, w4w, 6, 4);

    Rat lam1 = r_i64(1);
    Rat lam2 = r_i64(3);
    if (r_cmp(r_i64(0), lam1) >= 0 || r_cmp(lam1, lam2) >= 0) return false;

    Rat e1[4], e2[4], d1, d2;
    Mat b1[4], b2[4], r1, r2;
    faddeev4(&s4, lam1, 0, e1, b1, &d1, &r1);
    faddeev4(&s4, lam2, 0, e2, b2, &d2, &r2);
    Mat inv1 = mat_scale(r_div(r_i64(1), d1, &ok), &r1);
    Mat inv2 = mat_scale(r_div(r_i64(1), d2, &ok), &r2);
    if (!ok) return false;

    Rat lev1[6], dtn1[6], lev2[6], dtn2[6];
    compute_leverages_4(&inv1, lam1, u4, w4w, mid, lev1, dtn1);
    compute_leverages_4(&inv2, lam2, u4, w4w, mid, lev2, dtn2);

    for (int i = 0; i < 6; ++i) {
        bool up_ok = (mid == 53 && i == 0) ? (r_cmp(lev1[i], r_i64(1)) > 0) : (r_cmp(lev1[i], r_i64(1)) < 0);
        if (r_cmp(lev1[i], r_i64(0)) <= 0 || !up_ok) return false;
        if (r_cmp(lev2[i], r_i64(0)) <= 0 || r_cmp(lev2[i], r_i64(1)) >= 0) return false;
    }

    Rat deff1_sum = r_i64(0), deff2_sum = r_i64(0);
    for (int i = 0; i < 6; ++i) {
        deff1_sum = r_add(deff1_sum, lev1[i]);
        deff2_sum = r_add(deff2_sum, lev2[i]);
    }
    Mat ls1 = mat_scale(lam1, &s4);
    Mat ls1i = mat_mul(&ls1, &inv1);
    Rat deff1_tr = (mid == 54) ? mat_trace(&inv1) : mat_trace(&ls1i);
    Mat ls2 = mat_scale(lam2, &s4);
    Mat s4i2 = mat_mul(&s4, &inv2);
    Mat ls2i = mat_mul(&ls2, &inv2);
    Rat deff2_tr = (mid == 55) ? mat_trace(&s4i2) : mat_trace(&ls2i);
    if (!r_eq(deff1_sum, deff1_tr) || r_cmp(deff1_sum, r_i64(4)) >= 0) return false;
    if (!r_eq(deff2_sum, deff2_tr) || r_cmp(deff2_sum, r_i64(4)) >= 0) return false;

    Mat eye4 = mat_eye(4);
    Mat i_l2s = (mid == 47) ? mat_sub(&eye4, &ls2) : mat_add(&eye4, &ls2);
    for (int i = 0; i < 6; ++i) {
        bool mono_ok = (mid == 56 && i == 0) ? (r_cmp(lev1[i], lev2[i]) > 0) : (r_cmp(lev1[i], lev2[i]) < 0);
        if (!mono_ok) return false;

        Vec y1 = mat_vec(&r1, &u4[i]);
        Vec y2 = mat_vec(&r2, &u4[i]);
        Vec vv;
        vv.n = 4;
        for (int k = 0; k < 4; ++k) {
            vv.v[k] = r_sub(r_mul(r_mul(lam2, d1), y2.v[k]), r_mul(r_mul(lam1, d2), y1.v[k]));
        }
        Rat uy1 = vec_dot(&u4[i], &y1);
        Rat uy2 = vec_dot(&u4[i], &y2);
        Rat lhs_sos = r_mul(
            r_mul(r_mul(lam1, lam2), r_mul(d1, d2)),
            r_sub(r_mul(r_mul(lam2, d1), uy2), r_mul(r_mul(lam1, d2), uy1)));
        Vec mv = mat_vec(&i_l2s, &vv);
        Rat ny1 = vec_norm_sq(&y1);
        Rat d_lam = (mid == 57 && i == 0) ? r_i64(1) : r_sub(lam2, lam1);
        Rat sos_a = r_mul(lam1, vec_dot(&vv, &mv));
        Rat sos_b = r_mul(r_mul(r_mul(lam1, lam1), r_mul(d2, d2)), r_mul(d_lam, ny1));
        Rat rhs_sos = (mid == 48 && i == 0) ? r_sub(sos_a, sos_b) : r_add(sos_a, sos_b);
        if (!r_eq(lhs_sos, rhs_sos) || r_cmp(lhs_sos, r_i64(0)) <= 0) return false;

        bool res_ok = (mid == 58 && i == 0) ? (r_cmp(dtn2[i], dtn1[i]) > 0) : (r_cmp(dtn2[i], dtn1[i]) < 0);
        if (!res_ok) return false;
    }
    if (r_cmp(deff1_sum, deff2_sum) >= 0) return false;

    /* Grounded Ridge Bond-Laplacian */
    Rat p_sq[6][6];
    Rat slack[6];
    for (int i = 0; i < 6; ++i) {
        Vec zi = mat_vec(&inv1, &u4[i]);
        Rat norm_term = (mid == 60 && i == 1) ? vec_dot(&u4[i], &zi) : vec_norm_sq(&zi);
        slack[i] = (mid == 59 && i == 0) ? r_mul(lam1, norm_term) : r_mul(r_mul(lam1, w4w[i]), norm_term);
        Rat rsum = r_i64(0);
        for (int j = 0; j < 6; ++j) {
            Vec zj = mat_vec(&inv1, &u4[j]);
            Rat bij = vec_dot(&u4[i], &zj);
            p_sq[i][j] = r_mul(r_mul(r_mul(lam1, w4w[i]), r_mul(lam1, w4w[j])), r_mul(bij, bij));
            rsum = r_add(rsum, p_sq[i][j]);
        }
        if (!r_eq(r_sub(lev1[i], rsum), slack[i]) || r_cmp(slack[i], r_i64(0)) <= 0) return false;
    }

    Mat lap = mat_zero(6, 6);
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            if (i == j) {
                Rat fac = (mid == 62) ? r_add(r_i64(1), lev1[i]) : r_sub(r_i64(1), lev1[i]);
                lap.m[i][j] = r_mul(lev1[i], fac);
            } else {
                lap.m[i][j] = (mid == 61) ? p_sq[i][j] : r_neg(p_sq[i][j]);
            }
        }
    }

    Vec xp;
    xp.n = 6;
    static const int64_t xpi[6] = {2, -1, 3, -2, 1, -3};
    for (int i = 0; i < 6; ++i) xp.v[i] = r_i64(xpi[i]);
    Vec lx = mat_vec(&lap, &xp);
    Rat two_x_lx = r_mul(r_i64(2), vec_dot(&xp, &lx));
    Rat edge_sum = r_i64(0);
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            Rat diff = r_sub(xp.v[i], xp.v[j]);
            edge_sum = r_add(edge_sum, r_mul(p_sq[i][j], r_mul(diff, diff)));
        }
    }
    Rat ground_sum = r_i64(0);
    for (int i = 0; i < 6; ++i) {
        ground_sum = r_add(ground_sum, r_mul(slack[i], r_mul(xp.v[i], xp.v[i])));
    }
    ground_sum = r_mul(r_i64(mid == 63 ? 1 : 2), ground_sum);
    if (!r_eq(two_x_lx, r_add(edge_sum, ground_sum)) || r_cmp(two_x_lx, r_i64(0)) <= 0) return false;

    /* Spherical quadrature variance reduction */
    Rat p_unif[6], p_fost[6], p_skew[6];
    Rat pf_sum = r_i64(0);
    Rat fost_norm = (mid == 65) ? r_i64(6) : deff1_sum;
    for (int i = 0; i < 6; ++i) {
        p_unif[i] = r_frac(1, 6);
        p_fost[i] = r_div(lev1[i], fost_norm, &ok);
        if (!ok) return false;
        pf_sum = r_add(pf_sum, p_fost[i]);
        p_skew[i] = (i == 0) ? r_frac(1, 2) : r_frac(1, 10);
    }
    if (!r_eq(pf_sum, r_i64(1))) return false;

    Rat m_unif = r_i64(0), m_fost = r_i64(0), m_skew = r_i64(0);
    for (int i = 0; i < 6; ++i) {
        Rat lnum = (mid == 64) ? lev1[i] : r_mul(lev1[i], lev1[i]);
        m_unif = r_add(m_unif, r_div(lnum, p_unif[i], &ok));
        m_fost = r_add(m_fost, r_div(lnum, p_fost[i], &ok));
        m_skew = r_add(m_skew, r_div(lnum, p_skew[i], &ok));
        if (!ok) return false;
    }
    if (!r_eq(m_fost, r_mul(deff1_sum, deff1_sum))) return false;

    Rat pair_gap = r_i64(0);
    for (int i = 0; i < 6; ++i) {
        for (int j = i + 1; j < 6; ++j) {
            Rat d = r_sub(lev1[i], lev1[j]);
            pair_gap = r_add(pair_gap, (mid == 66) ? d : r_mul(d, d));
        }
    }
    if (!r_eq(r_sub(m_unif, m_fost), pair_gap) || r_cmp(pair_gap, r_i64(0)) <= 0) return false;
    if (r_cmp(m_skew, m_fost) <= 0) return false;

    Rat extreme_l = lev1[0];
    for (int i = 1; i < 6; ++i) {
        if (mid == 67) {
            if (r_cmp(lev1[i], extreme_l) < 0) extreme_l = lev1[i];
        } else {
            if (r_cmp(lev1[i], extreme_l) > 0) extreme_l = lev1[i];
        }
    }
    Rat unif_spike = r_mul(r_i64(6), extreme_l);
    if (r_cmp(unif_spike, deff1_sum) <= 0) return false;

    /* Isotropic 4-point S^3(3) control (radius 3, norm^2 = 9) */
    Vec iso_u[4];
    Rat iso_w[4];
    for (int i = 0; i < 4; ++i) {
        iso_u[i].n = 4;
        for (int j = 0; j < 4; ++j) iso_u[i].v[j] = r_i64(i == j ? 3 : 0);
        iso_w[i] = r_i64(1);
    }
    Mat iso_s = empirical_cov(iso_u, iso_w, 4, 4);
    Rat eiso[4], diso;
    Mat biso[4], riso;
    faddeev4(&iso_s, lam1, 0, eiso, biso, &diso, &riso);
    Mat inv_iso = mat_scale(r_div(r_i64(1), diso, &ok), &riso);
    if (!ok) return false;
    Rat iso_deff = r_i64(0), iso_lsq = r_i64(0);
    for (int i = 0; i < 4; ++i) {
        Vec zi = mat_vec(&inv_iso, &iso_u[i]);
        Rat lv = r_mul(lam1, r_mul(iso_w[i], vec_dot(&iso_u[i], &zi)));
        iso_deff = r_add(iso_deff, lv);
        iso_lsq = r_add(iso_lsq, r_mul(lv, lv));
    }
    Rat iso_gap = (mid == 68)
        ? r_add(r_mul(r_i64(4), iso_lsq), r_mul(iso_deff, iso_deff))
        : r_sub(r_mul(r_i64(4), iso_lsq), r_mul(iso_deff, iso_deff));
    if (!r_is_zero(iso_gap)) return false;

    /* Variance gap and isotropic control at lam2 = 3 (matching Lean sample_variance & isotropic_control) */
    Rat pair_gap_l2 = r_i64(0);
    for (int i = 0; i < 6; ++i) {
        for (int j = i + 1; j < 6; ++j) {
            Rat d2 = r_sub(lev2[i], lev2[j]);
            pair_gap_l2 = r_add(pair_gap_l2, r_mul(d2, d2));
        }
    }
    Rat l2_sq_sum = r_i64(0);
    for (int i = 0; i < 6; ++i) l2_sq_sum = r_add(l2_sq_sum, r_mul(lev2[i], lev2[i]));
    Rat m_unif_l2 = r_mul(r_i64(6), l2_sq_sum);
    if (!r_eq(r_sub(m_unif_l2, r_mul(deff2_sum, deff2_sum)), pair_gap_l2) || r_cmp(pair_gap_l2, r_i64(0)) <= 0) {
        return false;
    }

    Rat eiso2[4], diso2;
    Mat biso2[4], riso2;
    faddeev4(&iso_s, lam2, 0, eiso2, biso2, &diso2, &riso2);
    Mat inv_iso2 = mat_scale(r_div(r_i64(1), diso2, &ok), &riso2);
    if (!ok) return false;
    Rat iso_deff2 = r_i64(0), iso_lsq2 = r_i64(0);
    for (int i = 0; i < 4; ++i) {
        Vec zi = mat_vec(&inv_iso2, &iso_u[i]);
        Rat lv = r_mul(lam2, r_mul(iso_w[i], vec_dot(&iso_u[i], &zi)));
        iso_deff2 = r_add(iso_deff2, lv);
        iso_lsq2 = r_add(iso_lsq2, r_mul(lv, lv));
    }
    Rat iso_gap2 = r_sub(r_mul(r_i64(4), iso_lsq2), r_mul(iso_deff2, iso_deff2));
    if (!r_is_zero(iso_gap2)) return false;

    if (out) {
        for (int i = 0; i < 6; ++i) {
            out->lev1[i] = lev1[i];
            out->lev3[i] = lev2[i];
        }
        out->deff1 = deff1_sum;
        out->deff3 = deff2_sum;
        out->two_x_lx = two_x_lx;
        out->m_unif = m_unif;
        out->m_foster = m_fost;
        out->m_skew = m_skew;
        out->var_gap = pair_gap;
        out->var_gap_lam3 = pair_gap_l2;
        out->unif_spike = unif_spike;
        out->iso_gap = iso_gap;
        out->iso_gap_lam3 = iso_gap2;
    }
    return true;
}

/* ============================================================================
 * 8. Family 4 Verification (Mutants 69..88)
 * ============================================================================ */

typedef struct {
    Rat w, x, y, z;
} Quat;

static Quat q_mul(Quat p, Quat q, int mid) {
    Quat r;
    r.w = r_sub(r_sub(r_sub(r_mul(p.w, q.w), r_mul(p.x, q.x)), r_mul(p.y, q.y)), r_mul(p.z, q.z));
    r.x = r_sub(r_add(r_add(r_mul(p.w, q.x), r_mul(p.x, q.w)), r_mul(p.y, q.z)), r_mul(p.z, q.y));
    r.y = r_add(r_add(r_sub(r_mul(p.w, q.y), r_mul(p.x, q.z)), r_mul(p.y, q.w)), r_mul(p.z, q.x));
    if (mid == 69) {
        r.z = r_add(r_sub(r_sub(r_mul(p.w, q.z), r_mul(p.x, q.y)), r_mul(p.y, q.x)), r_mul(p.z, q.w));
    } else {
        r.z = r_add(r_sub(r_add(r_mul(p.w, q.z), r_mul(p.x, q.y)), r_mul(p.y, q.x)), r_mul(p.z, q.w));
    }
    return r;
}

static Rat q_norm_sq(Quat q, int mid) {
    Rat wx = (mid == 79)
        ? r_sub(r_mul(q.w, q.w), r_mul(q.x, q.x))
        : r_add(r_mul(q.w, q.w), r_mul(q.x, q.x));
    return r_add(wx, r_add(r_mul(q.y, q.y), r_mul(q.z, q.z)));
}

static bool q_eq(Quat a, Quat b) {
    return r_eq(a.w, b.w) && r_eq(a.x, b.x) && r_eq(a.y, b.y) && r_eq(a.z, b.z);
}

static Quat cayley_quat(Rat h, const Rat om[3], int mid, bool *ok) {
    Rat om_sq = r_add(r_add(r_mul(om[0], om[0]), r_mul(om[1], om[1])), r_mul(om[2], om[2]));
    Rat h2 = r_mul(h, h);
    Rat den = (mid == 70) ? r_sub(h2, om_sq) : r_add(h2, om_sq);
    if (r_cmp(den, r_i64(0)) <= 0) {
        *ok = false;
        Quat z = {r_i64(0), r_i64(0), r_i64(0), r_i64(0)};
        return z;
    }
    Rat nw = (mid == 71) ? r_add(h2, om_sq) : r_sub(h2, om_sq);
    Rat sv = (mid == 72) ? h : r_mul(r_i64(2), h);
    Quat q;
    q.w = r_div(nw, den, ok);
    q.x = r_div(r_mul(sv, om[0]), den, ok);
    q.y = r_div(r_mul(sv, om[1]), den, ok);
    q.z = r_div(r_mul(sv, om[2]), den, ok);
    return q;
}

static Mat cayley_mat4(Rat h, const Rat om[3], int mid, bool *ok) {
    Rat a = r_div(om[0], h, ok);
    Rat b = r_div(om[1], h, ok);
    Rat c = r_div(om[2], h, ok);
    Mat m = mat_zero(4, 4);
    m.m[0][1] = (mid == 80) ? a : r_neg(a); m.m[0][2] = r_neg(b); m.m[0][3] = r_neg(c);
    m.m[1][0] = a;                          m.m[1][2] = c;        m.m[1][3] = r_neg(b);
    m.m[2][0] = b;                          m.m[2][1] = r_neg(c); m.m[2][3] = a;
    m.m[3][0] = c;                          m.m[3][1] = b;        m.m[3][2] = r_neg(a);
    Mat eye4 = mat_eye(4);
    Mat im = mat_sub(&eye4, &m);
    Mat ip = mat_add(&eye4, &m);
    Mat inv = mat_inv_gj(&im, ok);
    if (mid == 88) {
        return mat_mul(&inv, &im);
    }
    return mat_mul(&inv, &ip);
}

static bool schmitt_step(Rat lo, Rat hi, bool active, Rat s, int mid) {
    if (active) {
        if (mid == 73) return r_cmp(s, lo) <= 0;
        if (mid == 74) return !(r_cmp(s, lo) < 0);
        if (mid == 75) return !(r_cmp(s, hi) <= 0);
        return !(r_cmp(s, lo) <= 0);
    } else {
        if (mid == 76) return r_cmp(s, hi) > 0;
        if (mid == 77) return r_cmp(s, lo) >= 0;
        return r_cmp(s, hi) >= 0;
    }
}

static bool single_gate_step(Rat tau, Rat s, int mid) {
    if (mid == 78) return r_cmp(s, tau) > 0;
    return r_cmp(s, tau) >= 0;
}

static bool run_gated_traj(const int64_t *sig, int len, Rat lo, Rat hi, Rat h,
                           Quat q0, const Rat omegas[4][3], const Mat cmat_pool[4], int mid,
                           bool *states_out, Quat *quats_out, int *flips_out, int *ret_out) {
    bool ok = true;
    Quat q = q0;
    bool active = false;
    int flips = 0, rets = 0;
    for (int t = 0; t < len; ++t) {
        Rat s = r_i64(sig[t]);
        bool nxt = schmitt_step(lo, hi, active, s, mid);
        if (mid == 84 || nxt != active) flips++;
        if (mid != 82) {
            active = nxt;
        }
        states_out[t] = active;
        if (active) {
            Quat q_prev = q;
            int om_idx = (mid == 86) ? ((t + 1) % 4) : (t % 4);
            Quat cq = cayley_quat(h, omegas[om_idx], mid, &ok);
            if (!ok) return false;
            q = q_mul(q_prev, cq, mid);
            /* Cross-check every active step against independent 4x4 matrix Cayley on actual q_prev */
            Vec qpv;
            qpv.n = 4;
            qpv.v[0] = q_prev.w; qpv.v[1] = q_prev.x; qpv.v[2] = q_prev.y; qpv.v[3] = q_prev.z;
            Vec qmv = mat_vec(&cmat_pool[t % 4], &qpv);
            Quat qm = {qmv.v[0], qmv.v[1], qmv.v[2], qmv.v[3]};
            if (!q_eq(q, qm)) return false;
            rets++;
        } else if (mid == 81) {
            Quat cq = cayley_quat(h, omegas[t % 4], 0, &ok);
            q = q_mul(q, cq, 0);
        }
        if (!r_eq(q_norm_sq(q, 0), r_i64(1))) return false;
        quats_out[t] = q;
    }
    *flips_out = flips;
    *ret_out = rets;
    return true;
}

static bool verify_family4(int mid, F4Out *out) {
    bool ok = true;
    Rat lo = r_i64(3);
    Rat hi = r_i64(8);
    Rat dmax = r_i64(2);
    Rat tau = r_i64(5);
    Rat h = r_i64(5);
    Quat q0 = {r_frac(3, 5), r_frac(4, 5), r_i64(0), r_i64(0)};
    if (r_cmp(lo, hi) >= 0 || r_cmp(dmax, r_i64(0)) <= 0) return false;
    if (!r_eq(q_norm_sq(q0, mid), r_i64(1))) return false;

    if (schmitt_step(lo, hi, true, lo, mid) != false) return false;
    if (schmitt_step(lo, hi, true, r_add(lo, r_i64(1)), mid) != true) return false;
    if (schmitt_step(lo, hi, false, hi, mid) != true) return false;
    if (schmitt_step(lo, hi, false, r_sub(hi, r_i64(1)), mid) != false) return false;
    if (single_gate_step(tau, tau, mid) != true) return false;
    if (single_gate_step(tau, r_sub(tau, r_i64(1)), mid) != false) return false;

    const Rat omegas[4][3] = {
        {r_i64(1), r_i64(2), r_i64(0)},
        {r_i64(-1), r_i64(1), r_i64(2)},
        {r_i64(2), r_i64(-1), r_i64(1)},
        {r_i64(0), r_i64(2), r_i64(-1)},
    };
    Vec q0v;
    q0v.n = 4;
    q0v.v[0] = q0.w; q0v.v[1] = q0.x; q0v.v[2] = q0.y; q0v.v[3] = q0.z;
    Mat eye4 = mat_eye(4);
    Mat cmat_pool[4];
    for (int i = 0; i < 4; ++i) {
        Quat cq = cayley_quat(h, omegas[i], mid, &ok);
        if (!ok || !r_eq(q_norm_sq(cq, 0), r_i64(1))) return false;
        Quat qh = q_mul(q0, cq, mid);
        if (!r_eq(q_norm_sq(qh, 0), r_i64(1))) return false;
        Mat cm = cayley_mat4(h, omegas[i], mid, &ok);
        if (!ok) return false;
        Mat cmt = mat_transpose(&cm);
        Mat orth = mat_mul(&cmt, &cm);
        if (!mat_eq(&orth, &eye4)) return false;
        Vec qmv = mat_vec(&cm, &q0v);
        Quat qm = {qmv.v[0], qmv.v[1], qmv.v[2], qmv.v[3]};
        if (!q_eq(qh, qm)) return false;
        cmat_pool[i] = cm;
    }

    static const int64_t clean_sig[12] = {1,3,5,7,4,2,6,7,5,3,2,4};
    bool st_c[12];
    Quat q_c[12];
    int fl_c = 0, ret_c = 0;
    if (!run_gated_traj(clean_sig, 12, lo, hi, h, q0, omegas, cmat_pool, mid, st_c, q_c, &fl_c, &ret_c)) return false;
    if (fl_c != 0 || ret_c != 0) return false;
    for (int i = 0; i < 12; ++i) {
        if (st_c[i] || !q_eq(q_c[i], q0)) return false;
    }

    static const int64_t chat_sig[16] = {9,4,6,4,6,4,6,4,6,4,6,4,6,4,6,4};
    bool st_b[16];
    Quat q_b[16];
    int fl_b = 0, ret_b = 0;
    if (!run_gated_traj(chat_sig, 16, lo, hi, h, q0, omegas, cmat_pool, mid, st_b, q_b, &fl_b, &ret_b)) return false;
    int sfl_b = 0;
    bool sa = false;
    for (int i = 0; i < 16; ++i) {
        bool nxt = single_gate_step(tau, r_i64(chat_sig[i]), mid);
        if (nxt != sa) sfl_b++;
        if (mid != 83) sa = nxt;
    }
    if (sfl_b != 16 || fl_b != 1 || ret_b != 16) return false;
    for (int i = 0; i < 16; ++i) if (!st_b[i]) return false;

    static const int64_t dwell_sig[7] = {8,6,4,2,4,6,8};
    for (int i = 0; i < 6; ++i) {
        int64_t diff = (mid == 85) ? (dwell_sig[i + 1] + dwell_sig[i]) : (dwell_sig[i + 1] - dwell_sig[i]);
        if (diff < 0) diff = -diff;
        if (r_cmp(r_i64(diff), dmax) > 0) return false;
    }
    bool st_d[7];
    Quat q_d[7];
    int fl_d = 0, ret_d = 0;
    if (!run_gated_traj(dwell_sig, 7, lo, hi, h, q0, omegas, cmat_pool, mid, st_d, q_d, &fl_d, &ret_d)) return false;
    static const bool exp_st[7] = {true, true, true, false, false, false, true};
    for (int i = 0; i < 7; ++i) if (st_d[i] != exp_st[i]) return false;

    /* Derive active and locked dwell durations dynamically from simulated Schmitt transitions */
    int t_act = 0;
    while (t_act < 7 && st_d[t_act]) t_act++;
    int active_dwell = t_act;
    int t_lock = t_act;
    while (t_lock < 7 && !st_d[t_lock]) t_lock++;
    int locked_dwell = t_lock - t_act;
    Rat gap_thresh = (mid == 87) ? r_add(hi, lo) : r_sub(hi, lo);
    if (active_dwell <= 0 || locked_dwell <= 0) return false;
    if (r_cmp(r_mul(r_i64(active_dwell), dmax), gap_thresh) < 0) return false;
    if (r_cmp(r_mul(r_i64(locked_dwell), dmax), gap_thresh) < 0) return false;
    if (r_cmp(r_mul(r_i64(active_dwell - 1), dmax), r_sub(hi, lo)) >= 0) return false;
    if (r_cmp(r_mul(r_i64(locked_dwell - 1), dmax), r_sub(hi, lo)) >= 0) return false;
    if (!q_eq(q_d[3], q_d[4]) || !q_eq(q_d[4], q_d[5])) return false;
    if (fl_d != 3 || ret_d != 4) return false;

    if (out) {
        out->clean_flips = fl_c;
        out->clean_retractions = ret_c;
        out->chatter_single_flips = sfl_b;
        out->chatter_schmitt_flips = fl_b;
        out->chatter_reduction = r_frac(sfl_b - fl_b, sfl_b);
        out->dwell_min = active_dwell;
        out->dwell_flips = fl_d;
        out->dwell_retractions = ret_d;
        out->dwell_final_q[0] = q_d[6].w;
        out->dwell_final_q[1] = q_d[6].x;
        out->dwell_final_q[2] = q_d[6].y;
        out->dwell_final_q[3] = q_d[6].z;
    }
    return true;
}

/* ============================================================================
 * 9. Full Certificate & 88-Mutant Runner + JSON Emitter
 * ============================================================================ */

#define MUTANTS_TOTAL 88

static bool run_all_families(int mid, F1Out *f1, F2Out *f2, F3Out *f3, F4Out *f4) {
    if (!verify_family1((mid >= 1 && mid <= 22) ? mid : 0, f1)) return false;
    if (!verify_family2((mid >= 23 && mid <= 46) ? mid : 0, f2)) return false;
    if (!verify_family3((mid >= 47 && mid <= 68) ? mid : 0, f3)) return false;
    if (!verify_family4((mid >= 69 && mid <= 88) ? mid : 0, f4)) return false;
    return true;
}

static bool f1_eq(const F1Out *a, const F1Out *b) {
    return r_eq(a->det_2x2, b->det_2x2) && r_eq(a->wt_loss_opt, b->wt_loss_opt)
        && r_eq(a->wt_loss_pert, b->wt_loss_pert) && r_eq(a->wt_excess, b->wt_excess)
        && r_eq(a->amgm_ceil, b->amgm_ceil) && r_eq(a->amgm_dist_mu2, b->amgm_dist_mu2)
        && r_eq(a->pt_det_dual, b->pt_det_dual) && r_eq(a->pt_det_primal, b->pt_det_primal);
}

static bool f2_eq(const F2Out *a, const F2Out *b) {
    for (int i = 0; i < 3; ++i) if (!r_eq(a->d3_e[i], b->d3_e[i])) return false;
    for (int i = 0; i < 4; ++i) if (!r_eq(a->d4_e[i], b->d4_e[i])) return false;
    return r_eq(a->d3_det, b->d3_det) && r_eq(a->d3_deff, b->d3_deff)
        && r_eq(a->d4_det, b->d4_det) && r_eq(a->d4_deff, b->d4_deff)
        && r_eq(a->d4_wt_tr, b->d4_wt_tr) && r_eq(a->d4_rk2_det, b->d4_rk2_det)
        && r_eq(a->d4_rk2_deff, b->d4_rk2_deff);
}

static bool f3_eq(const F3Out *a, const F3Out *b) {
    for (int i = 0; i < 6; ++i) {
        if (!r_eq(a->lev1[i], b->lev1[i]) || !r_eq(a->lev3[i], b->lev3[i])) return false;
    }
    return r_eq(a->deff1, b->deff1) && r_eq(a->deff3, b->deff3)
        && r_eq(a->two_x_lx, b->two_x_lx) && r_eq(a->m_unif, b->m_unif)
        && r_eq(a->m_foster, b->m_foster) && r_eq(a->m_skew, b->m_skew)
        && r_eq(a->var_gap, b->var_gap) && r_eq(a->var_gap_lam3, b->var_gap_lam3)
        && r_eq(a->unif_spike, b->unif_spike)
        && r_eq(a->iso_gap, b->iso_gap) && r_eq(a->iso_gap_lam3, b->iso_gap_lam3);
}

static bool f4_eq(const F4Out *a, const F4Out *b) {
    for (int i = 0; i < 4; ++i) if (!r_eq(a->dwell_final_q[i], b->dwell_final_q[i])) return false;
    return a->clean_flips == b->clean_flips && a->clean_retractions == b->clean_retractions
        && a->chatter_single_flips == b->chatter_single_flips
        && a->chatter_schmitt_flips == b->chatter_schmitt_flips
        && r_eq(a->chatter_reduction, b->chatter_reduction)
        && a->dwell_min == b->dwell_min && a->dwell_flips == b->dwell_flips
        && a->dwell_retractions == b->dwell_retractions;
}

static bool run_full_cert(F1Out *f1, F2Out *f2, F3Out *f3, F4Out *f4, int *killed_out) {
    if (!verify_arbitrary_precision()) return false;
    if (!run_all_families(0, f1, f2, f3, f4)) return false;
    BiMark after_nominal = bi_arena_mark();
    int killed = 0;
    for (int mid = 1; mid <= MUTANTS_TOTAL; ++mid) {
        bool survived = run_all_families(mid, NULL, NULL, NULL, NULL);
        bi_arena_rewind(after_nominal);
        if (survived) {
            fprintf(stderr, "ERROR: mutant %d survived!\n", mid);
            return false;
        }
        killed++;
    }
    F1Out p1; F2Out p2; F3Out p3; F4Out p4;
    if (!run_all_families(0, &p1, &p2, &p3, &p4)) {
        bi_arena_rewind(after_nominal);
        return false;
    }
    bool same = f1_eq(f1, &p1) && f2_eq(f2, &p2) && f3_eq(f3, &p3) && f4_eq(f4, &p4);
    bi_arena_rewind(after_nominal);
    if (!same) return false;
    *killed_out = killed;
    return killed == MUTANTS_TOTAL;
}

static void emit_r(FILE *fp, Rat x) {
    char *ns = bi_to_str_alloc(&x.num);
    BigInt one = bi_from_i64(1);
    if (bi_cmp(&x.den, &one) == 0) {
        if (fprintf(fp, "\"%s\"", ns) < 0) {
            free(ns);
            die_fatal("emit_r fprintf failed");
        }
    } else {
        char *ds = bi_to_str_alloc(&x.den);
        if (fprintf(fp, "\"%s/%s\"", ns, ds) < 0) {
            free(ds);
            free(ns);
            die_fatal("emit_r fprintf failed");
        }
        free(ds);
    }
    free(ns);
}

static void emit_json(FILE *fp, const F1Out *f1, const F2Out *f2, const F3Out *f3, const F4Out *f4, int killed) {
    /* Exact lexicographically sorted keys matching json.dumps(..., sort_keys=True, separators=(",", ":")) */
    fputs("{\"all_pass\":true,\"family1_wt_nrem_caelis_resolvent\":{", fp);
    fputs("\"amgm_ceiling_at_a\":", fp); emit_r(fp, f1->amgm_ceil);
    fputs(",\"amgm_dist_at_mu2\":", fp); emit_r(fp, f1->amgm_dist_mu2);
    fputs(",\"det_i_plus_lam_s_2x2\":", fp); emit_r(fp, f1->det_2x2);
    fputs(",\"pushthrough_det_dual_3x3\":", fp); emit_r(fp, f1->pt_det_dual);
    fputs(",\"pushthrough_det_primal_2x2\":", fp); emit_r(fp, f1->pt_det_primal);
    fputs(",\"wt_loss_opt\":", fp); emit_r(fp, f1->wt_loss_opt);
    fputs(",\"wt_loss_pert\":", fp); emit_r(fp, f1->wt_loss_pert);
    fputs(",\"wt_variational_excess\":", fp); emit_r(fp, f1->wt_excess);

    fputs("},\"family2_faddeev_d3_d4_zero_cholesky\":{", fp);
    fputs("\"d3_deff\":", fp); emit_r(fp, f2->d3_deff);
    fputs(",\"d3_det_i_plus_lam_s\":", fp); emit_r(fp, f2->d3_det);
    fputs(",\"d3_e_poly\":[", fp);
    for (int i = 0; i < 3; ++i) { if (i) fputc(',', fp); emit_r(fp, f2->d3_e[i]); }
    fputs("],\"d4_deff_lam2\":", fp); emit_r(fp, f2->d4_deff);
    fputs(",\"d4_det_i_plus_lam_s_lam2\":", fp); emit_r(fp, f2->d4_det);
    fputs(",\"d4_e_poly\":[", fp);
    for (int i = 0; i < 4; ++i) { if (i) fputc(',', fp); emit_r(fp, f2->d4_e[i]); }
    fputs("],\"d4_rk2_deff_lam2\":", fp); emit_r(fp, f2->d4_rk2_deff);
    fputs(",\"d4_rk2_det_lam2\":", fp); emit_r(fp, f2->d4_rk2_det);
    fputs(",\"d4_wt_trace\":", fp); emit_r(fp, f2->d4_wt_tr);

    fputs("},\"family3_foster_leverage_quadrature\":{", fp);
    fputs("\"bond_laplacian_2xLx\":", fp); emit_r(fp, f3->two_x_lx);
    fputs(",\"deff_lam1\":", fp); emit_r(fp, f3->deff1);
    fputs(",\"deff_lam3\":", fp); emit_r(fp, f3->deff3);
    fputs(",\"isotropic_control_gap\":", fp); emit_r(fp, f3->iso_gap);
    fputs(",\"isotropic_control_gap_lam3\":", fp); emit_r(fp, f3->iso_gap_lam3);
    fputs(",\"leverages_lam1\":[", fp);
    for (int i = 0; i < 6; ++i) { if (i) fputc(',', fp); emit_r(fp, f3->lev1[i]); }
    fputs("],\"leverages_lam3\":[", fp);
    for (int i = 0; i < 6; ++i) { if (i) fputc(',', fp); emit_r(fp, f3->lev3[i]); }
    fputs("],\"quad_m_foster_lam1\":", fp); emit_r(fp, f3->m_foster);
    fputs(",\"quad_m_skew_lam1\":", fp); emit_r(fp, f3->m_skew);
    fputs(",\"quad_m_unif_lam1\":", fp); emit_r(fp, f3->m_unif);
    fputs(",\"quad_unif_max_spike\":", fp); emit_r(fp, f3->unif_spike);
    fputs(",\"quad_var_reduction_gap\":", fp); emit_r(fp, f3->var_gap);
    fputs(",\"quad_var_reduction_gap_lam3\":", fp); emit_r(fp, f3->var_gap_lam3);

    fputs("},\"family4_schmitt_cayley_su2_framelock\":{", fp);
    fputs("\"chatter_flip_reduction\":", fp); emit_r(fp, f4->chatter_reduction);
    fprintf(fp, ",\"chatter_schmitt_flips\":%d", f4->chatter_schmitt_flips);
    fprintf(fp, ",\"chatter_single_flips\":%d", f4->chatter_single_flips);
    fprintf(fp, ",\"clean_flips\":%d", f4->clean_flips);
    fprintf(fp, ",\"clean_retractions\":%d", f4->clean_retractions);
    fputs(",\"dwell_final_quat\":[", fp);
    for (int i = 0; i < 4; ++i) { if (i) fputc(',', fp); emit_r(fp, f4->dwell_final_q[i]); }
    fprintf(fp, "],\"dwell_flips\":%d", f4->dwell_flips);
    fprintf(fp, ",\"dwell_min_steps\":%d", f4->dwell_min);
    fprintf(fp, ",\"dwell_retractions\":%d", f4->dwell_retractions);

    fprintf(fp, "},\"mutants_killed\":%d,\"mutants_total\":%d,\"restored_control_ok\":true,\"schema\":\"caelis-sleep-resolvent-cert-v1\"}\n",
            killed, MUTANTS_TOTAL);
}

/* ============================================================================
 * 10. High-Throughput Kernel Benchmarks (--bench):
 *     Zero-Cholesky d=4 Faddeev-LeVerrier WT-NREM vs Dense 4x4 Pivoted Solve
 * ============================================================================ */

static double now_sec(void) {
    struct timespec ts;
    if (timespec_get(&ts, TIME_UTC) != TIME_UTC) {
        die_fatal("timespec_get failed");
    }
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

typedef struct {
    double m[4][4];
} Mat4f;

static void faddeev4_wt_nrem_f64(const Mat4f *sm, const Mat4f *wm,
                                 double lam, double gamma, Mat4f *outm) {
    const double (*s)[4] = sm->m;
    const double (*w)[4] = wm->m;
    double (*out)[4] = outm->m;
    double e1 = s[0][0] + s[1][1] + s[2][2] + s[3][3];
    double b1[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            b1[i][j] = (i == j ? e1 : 0.0) - s[i][j];
        }
    }
    double sb1[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            sb1[i][j] = s[i][0]*b1[0][j] + s[i][1]*b1[1][j] + s[i][2]*b1[2][j] + s[i][3]*b1[3][j];
        }
    }
    double e2 = 0.5 * (sb1[0][0] + sb1[1][1] + sb1[2][2] + sb1[3][3]);
    double b2[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            b2[i][j] = (i == j ? e2 : 0.0) - sb1[i][j];
        }
    }
    double sb2[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            sb2[i][j] = s[i][0]*b2[0][j] + s[i][1]*b2[1][j] + s[i][2]*b2[2][j] + s[i][3]*b2[3][j];
        }
    }
    double e3 = (sb2[0][0] + sb2[1][1] + sb2[2][2] + sb2[3][3]) / 3.0;
    double b3[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            b3[i][j] = (i == j ? e3 : 0.0) - sb2[i][j];
        }
    }
    double tr_sb3 = 0.0;
    for (int i = 0; i < 4; ++i) {
        tr_sb3 += s[i][0]*b3[0][i] + s[i][1]*b3[1][i] + s[i][2]*b3[2][i] + s[i][3]*b3[3][i];
    }
    double e4 = 0.25 * tr_sb3;
    double l2 = lam * lam, l3 = l2 * lam, l4 = l3 * lam;
    double inv_d = 1.0 / (1.0 + lam * e1 + l2 * e2 + l3 * e3 + l4 * e4);
    double omg = (1.0 - gamma) * inv_d;
    double filt[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            double r_ij = (i == j ? 1.0 : 0.0) + lam * b1[i][j] + l2 * b2[i][j] + l3 * b3[i][j];
            filt[i][j] = (i == j ? 1.0 : 0.0) - omg * r_ij;
        }
    }
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            out[i][j] = w[i][0]*filt[0][j] + w[i][1]*filt[1][j] + w[i][2]*filt[2][j] + w[i][3]*filt[3][j];
        }
    }
}

static void gauss4_wt_nrem_f64(const Mat4f *sm, const Mat4f *wm,
                               double lam, double gamma, Mat4f *outm) {
    const double (*s)[4] = sm->m;
    const double (*w)[4] = wm->m;
    double (*out)[4] = outm->m;
    double a[4][8];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            a[i][j] = (i == j ? 1.0 : 0.0) + lam * s[i][j];
            a[i][4 + j] = (i == j ? 1.0 : 0.0);
        }
    }
    for (int col = 0; col < 4; ++col) {
        int piv = col;
        double best = fabs(a[col][col]);
        for (int r = col + 1; r < 4; ++r) {
            double v = fabs(a[r][col]);
            if (v > best) { best = v; piv = r; }
        }
        if (piv != col) {
            for (int j = col; j < 8; ++j) {
                double t = a[col][j]; a[col][j] = a[piv][j]; a[piv][j] = t;
            }
        }
        double inv_p = 1.0 / a[col][col];
        for (int j = col; j < 8; ++j) a[col][j] *= inv_p;
        for (int r = 0; r < 4; ++r) {
            if (r != col) {
                double f = a[r][col];
                for (int j = col; j < 8; ++j) a[r][j] -= f * a[col][j];
            }
        }
    }
    double omg = 1.0 - gamma;
    double filt[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            filt[i][j] = (i == j ? 1.0 : 0.0) - omg * a[i][4 + j];
        }
    }
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            out[i][j] = w[i][0]*filt[0][j] + w[i][1]*filt[1][j] + w[i][2]*filt[2][j] + w[i][3]*filt[3][j];
        }
    }
}

typedef void (*wt_kernel_fn)(const Mat4f *s, const Mat4f *w,
                             double lam, double gamma, Mat4f *out);

static uint64_t bench_splitmix64(uint64_t *state) {
    const uintmax_t mask = (uintmax_t)UINT64_MAX;
    uintmax_t z = ((uintmax_t)(*state) + UINTMAX_C(0x9e3779b97f4a7c15)) & mask;
    *state = (uint64_t)z;
    z = ((z ^ (z >> 30)) * UINTMAX_C(0xbf58476d1ce4e5b9)) & mask;
    z = ((z ^ (z >> 27)) * UINTMAX_C(0x94d049bb133111eb)) & mask;
    return (uint64_t)((z ^ (z >> 31)) & mask);
}

static double bench_unit_f64(uint64_t *state) {
    uint64_t r = bench_splitmix64(state) >> 11;
    return ((double)r * (1.0 / 9007199254740992.0)) * 2.0 - 1.0;
}

typedef struct {
    double v[3];
} Vec3f;

static void cayley_mat4_f64_apply(const Vec3f *om, const double q_in[4],
                                  double q_out[4], double *orth_err_out) {
    double a = om->v[0], b = om->v[1], c = om->v[2];
    double m[4][4] = {
        { 0.0, -a, -b, -c },
        {   a, 0.0,  c, -b },
        {   b, -c, 0.0,  a },
        {   c,  b, -a, 0.0 }
    };
    double aug[4][8];
    double ip[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            double id = (i == j) ? 1.0 : 0.0;
            aug[i][j] = id - m[i][j];
            aug[i][4 + j] = id;
            ip[i][j] = id + m[i][j];
        }
    }
    for (int col = 0; col < 4; ++col) {
        int piv = col;
        double best = fabs(aug[col][col]);
        for (int r = col + 1; r < 4; ++r) {
            double v = fabs(aug[r][col]);
            if (v > best) { best = v; piv = r; }
        }
        if (piv != col) {
            for (int j = col; j < 8; ++j) {
                double t = aug[col][j]; aug[col][j] = aug[piv][j]; aug[piv][j] = t;
            }
        }
        double inv_p = 1.0 / aug[col][col];
        for (int j = col; j < 8; ++j) aug[col][j] *= inv_p;
        for (int r = 0; r < 4; ++r) {
            if (r != col) {
                double f = aug[r][col];
                for (int j = col; j < 8; ++j) aug[r][j] -= f * aug[col][j];
            }
        }
    }
    double cm[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            double acc = 0.0;
            for (int k = 0; k < 4; ++k) acc += aug[i][4 + k] * ip[k][j];
            cm[i][j] = acc;
        }
    }
    double max_orth = 0.0;
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            double dot = 0.0;
            for (int k = 0; k < 4; ++k) dot += cm[k][i] * cm[k][j];
            double err = fabs(dot - (i == j ? 1.0 : 0.0));
            if (err > max_orth) max_orth = err;
        }
        double acc = 0.0;
        for (int k = 0; k < 4; ++k) acc += cm[i][k] * q_in[k];
        q_out[i] = acc;
    }
    *orth_err_out = max_orth;
}

static void schmitt_cayley_64step_f64(const Vec3f *om_pool, int pool_mask, int base,
                                      const int sig[64], double q_out[4]) {
    double qw = 0.6, qx = 0.8, qy = 0.0, qz = 0.0;
    bool active = false;
    for (int t = 0; t < 64; ++t) {
        int s = sig[t];
        active = active ? !(s <= 3) : (s >= 8);
        if (active) {
            int op = (base + t) & pool_mask;
            double w1 = om_pool[op].v[0], w2 = om_pool[op].v[1], w3 = om_pool[op].v[2];
            double om_sq = w1*w1 + w2*w2 + w3*w3;
            double d = 1.0 + om_sq;
            double cw = (1.0 - om_sq) / d;
            double cx = (2.0 * w1) / d, cy = (2.0 * w2) / d, cz = (2.0 * w3) / d;
            double nw = qw*cw - qx*cx - qy*cy - qz*cz;
            double nx = qw*cx + qx*cw + qy*cz - qz*cy;
            double ny = qw*cy - qx*cz + qy*cw + qz*cx;
            double nz = qw*cz + qx*cy - qy*cx + qz*cw;
            qw = nw; qx = nx; qy = ny; qz = nz;
        }
    }
    q_out[0] = qw; q_out[1] = qx; q_out[2] = qy; q_out[3] = qz;
}

typedef void (*schmitt_kernel_fn)(const Vec3f *om_pool, int pool_mask, int base,
                                  const int sig[64], double q_out[4]);

static void run_bench(void) {
    /* 1. Full exact certificate + 88-mutant rate */
    F1Out f1; F2Out f2; F3Out f3; F4Out f4;
    int killed = 0;
    const int cert_iters = 5;
    double t0 = now_sec();
    for (int it = 0; it < cert_iters; ++it) {
        BiMark bm = bi_arena_mark();
        if (!run_full_cert(&f1, &f2, &f3, &f4, &killed)) die_fatal("bench cert failed");
        bi_arena_rewind(bm);
    }
    double t1 = now_sec();
    double dt_cert = t1 - t0;
    if (!(dt_cert > 0.0) || !isfinite(dt_cert)) die_fatal("non-positive cert bench elapsed time");
    if (printf("bench full_cert_88mut: %.2f cert/s (%.3f ms/cert)\n",
               (double)cert_iters / dt_cert, 1e3 * dt_cert / (double)cert_iters) < 0) {
        die_fatal("printf failed");
    }

    /* 2. Runtime-varying 1024-matrix pool + indirect volatile dispatch + full 16-entry consumption */
    enum { POOL_N = 1024 };
    static Mat4f s_pool[POOL_N];
    static Mat4f w_pool[POOL_N];
    static double lam_pool[POOL_N];
    static double gam_pool[POOL_N];
    volatile uint64_t seed_barrier = UINT64_C(0x243f6a8885a308d3);
    uint64_t rng = seed_barrier;
    for (int p = 0; p < POOL_N; ++p) {
        double a[4][4];
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 4; ++j) {
                a[i][j] = bench_unit_f64(&rng);
                w_pool[p].m[i][j] = bench_unit_f64(&rng) * 2.0;
            }
        }
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 4; ++j) {
                double acc = (i == j) ? 0.5 : 0.0;
                for (int k = 0; k < 4; ++k) acc += a[k][i] * a[k][j];
                s_pool[p].m[i][j] = acc;
            }
        }
        lam_pool[p] = 0.5 + fabs(bench_unit_f64(&rng)) * 2.5;
        gam_pool[p] = 0.1 + fabs(bench_unit_f64(&rng)) * 0.6;
    }

    volatile wt_kernel_fn fn_fl = faddeev4_wt_nrem_f64;
    volatile wt_kernel_fn fn_gj = gauss4_wt_nrem_f64;
    wt_kernel_fn call_fl = fn_fl;
    wt_kernel_fn call_gj = fn_gj;

    Mat4f out_fl, out_gj;
    double max_err = 0.0;
    for (int p = 0; p < POOL_N; ++p) {
        call_fl(&s_pool[p], &w_pool[p], lam_pool[p], gam_pool[p], &out_fl);
        call_gj(&s_pool[p], &w_pool[p], lam_pool[p], gam_pool[p], &out_gj);
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 4; ++j) {
                if (!isfinite(out_fl.m[i][j]) || !isfinite(out_gj.m[i][j])) {
                    die_fatal("non-finite benchmark kernel output");
                }
                double e = fabs(out_fl.m[i][j] - out_gj.m[i][j]);
                if (e > max_err) max_err = e;
            }
        }
    }
    if (!isfinite(max_err) || max_err > 1e-11) {
        die_fatal("faddeev4 vs gauss4 benchmark error exceeded 1e-11");
    }

    const uint32_t n_ops = UINT32_C(400000);
    double acc_fl = 0.0;
    double tf0 = now_sec();
    for (uint32_t k = 0; k < n_ops; ++k) {
        size_t p = (size_t)(k & (uint32_t)(POOL_N - 1));
        call_fl(&s_pool[p], &w_pool[p], lam_pool[p], gam_pool[p], &out_fl);
        double row_sum = 0.0;
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 4; ++j) row_sum += out_fl.m[i][j];
        }
        acc_fl += row_sum;
    }
    double tf1 = now_sec();

    double acc_gj = 0.0;
    double tg0 = now_sec();
    for (uint32_t k = 0; k < n_ops; ++k) {
        size_t p = (size_t)(k & (uint32_t)(POOL_N - 1));
        call_gj(&s_pool[p], &w_pool[p], lam_pool[p], gam_pool[p], &out_gj);
        double row_sum = 0.0;
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 4; ++j) row_sum += out_gj.m[i][j];
        }
        acc_gj += row_sum;
    }
    double tg1 = now_sec();

    volatile double sink_fl = acc_fl;
    volatile double sink_gj = acc_gj;
    double dt_fl = tf1 - tf0;
    double dt_gj = tg1 - tg0;
    if (!isfinite(dt_fl) || !(dt_fl > 0.0) || !isfinite(dt_gj) || !(dt_gj > 0.0)
        || !isfinite(sink_fl) || !isfinite(sink_gj)) {
        die_fatal("invalid matrix benchmark timing or accumulator");
    }
    if (fabs((double)sink_fl - (double)sink_gj) > 1e-6 * fabs((double)sink_gj) + 1e-9) {
        die_fatal("faddeev4 and gauss4 benchmark accumulators diverged");
    }
    double fl_mops = (double)n_ops / (dt_fl * 1e6);
    double gj_mops = (double)n_ops / (dt_gj * 1e6);
    if (printf("bench faddeev4_wt_nrem_f64: %.2f Mops/s (vs gauss4 %.2f Mops/s, ratio %.2fx, max_abs_err=%.3e)\n",
               fl_mops, gj_mops, fl_mops / gj_mops, max_err) < 0) {
        die_fatal("printf failed");
    }

    /* 3. Schmitt-gated 64-step SU(2) Cayley frame-lock kernel over runtime-varying omegas
     *    with repeated locking/unlocking transitions and pre-timing matrix-Cayley validation. */
    static Vec3f om_pool[POOL_N];
    for (int p = 0; p < POOL_N; ++p) {
        om_pool[p].v[0] = bench_unit_f64(&rng) * 0.4;
        om_pool[p].v[1] = bench_unit_f64(&rng) * 0.4;
        om_pool[p].v[2] = bench_unit_f64(&rng) * 0.4;
    }
    int sig64[64];
    for (int t = 0; t < 64; ++t) {
        /* 8-step cycle [9, 6, 4, 2, 4, 6, 8, 5]: crosses hi=8 and lo=3 repeatedly */
        static const int pat[8] = {9, 6, 4, 2, 4, 6, 8, 5};
        sig64[t] = pat[t & 7];
    }

    volatile schmitt_kernel_fn fn_sc = schmitt_cayley_64step_f64;
    schmitt_kernel_fn call_sc = fn_sc;

    /* Pre-timing validation across all POOL_N starting offsets against independent 4x4 matrix Cayley */
    double max_q_err = 0.0;
    double max_orth_err = 0.0;
    double max_norm_err = 0.0;
    for (int p = 0; p < POOL_N; ++p) {
        double q_kern[4];
        call_sc(om_pool, POOL_N - 1, p, sig64, q_kern);

        double q_ref[4] = {0.6, 0.8, 0.0, 0.0};
        bool active = false;
        int flips = 0;
        for (int t = 0; t < 64; ++t) {
            int s = sig64[t];
            bool nxt = active ? !(s <= 3) : (s >= 8);
            if (nxt != active) flips++;
            active = nxt;
            if (active) {
                double q_next[4];
                double orth_err = 0.0;
                cayley_mat4_f64_apply(&om_pool[(p + t) & (POOL_N - 1)], q_ref, q_next, &orth_err);
                if (!isfinite(orth_err) || orth_err > 1e-12) {
                    die_fatal("floating-point Cayley matrix orthogonality validation failed");
                }
                if (orth_err > max_orth_err) max_orth_err = orth_err;
                for (int c = 0; c < 4; ++c) q_ref[c] = q_next[c];
            }
        }
        if (flips < 16) die_fatal("benchmark Schmitt trajectory must exercise repeated lock/unlock flips");
        double nsq = 0.0;
        for (int c = 0; c < 4; ++c) {
            if (!isfinite(q_kern[c]) || !isfinite(q_ref[c])) {
                die_fatal("non-finite quaternion output in benchmark validation");
            }
            double e = fabs(q_kern[c] - q_ref[c]);
            if (e > max_q_err) max_q_err = e;
            nsq += q_kern[c] * q_kern[c];
        }
        double nerr = fabs(nsq - 1.0);
        if (nerr > max_norm_err) max_norm_err = nerr;
    }
    if (!isfinite(max_q_err) || max_q_err > 1e-12 || !isfinite(max_norm_err) || max_norm_err > 1e-12) {
        die_fatal("Schmitt-Cayley floating-point benchmark accuracy validation failed");
    }

    const uint32_t n_traj = UINT32_C(500000);
    double acc_q = 0.0;
    double ts0 = now_sec();
    for (uint32_t k = 0; k < n_traj; ++k) {
        double q_out[4];
        int base = (int)(k & (uint32_t)(POOL_N - 1));
        call_sc(om_pool, POOL_N - 1, base, sig64, q_out);
        acc_q += q_out[0] + q_out[1] + q_out[2] + q_out[3];
    }
    double ts1 = now_sec();
    volatile double sink_q = acc_q;
    double dt_s = ts1 - ts0;
    if (!isfinite(dt_s) || !(dt_s > 0.0) || !isfinite(sink_q)) {
        die_fatal("invalid Schmitt-Cayley benchmark timing or accumulator");
    }
    if (printf("bench schmitt_cayley_su2_64step: %.2f Mtraj/s (max_quat_err=%.3e, max_orth_err=%.3e, max_norm_err=%.3e, sink=%.6f)\n",
               (double)n_traj / (dt_s * 1e6), max_q_err, max_orth_err, max_norm_err, (double)sink_q * 1e-6) < 0) {
        die_fatal("printf failed");
    }
}

int main(int argc, char **argv) {
    if (atexit(bi_arena_destroy) != 0) {
        fprintf(stderr, "atexit registration failed.\n");
        return 2;
    }
    const char *out_path = NULL;
    bool bench = false;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
            out_path = argv[++i];
        } else if (strcmp(argv[i], "--bench") == 0) {
            bench = true;
        } else {
            fprintf(stderr, "Usage: %s [--out PATH] [--bench]\n", argv[0]);
            return 2;
        }
    }
    if (bench) {
        run_bench();
        if (fflush(stdout) != 0 || ferror(stdout)) {
            fprintf(stderr, "Benchmark output flush failed.\n");
            return 1;
        }
        return 0;
    }
    F1Out f1; F2Out f2; F3Out f3; F4Out f4;
    int killed = 0;
    if (!run_full_cert(&f1, &f2, &f3, &f4, &killed)) {
        fprintf(stderr, "Verification failed.\n");
        return 1;
    }
    FILE *fp = stdout;
    if (out_path) {
        fp = fopen(out_path, "wb");
        if (!fp) {
            perror("fopen");
            return 1;
        }
    }
    emit_json(fp, &f1, &f2, &f3, &f4, killed);
    if (ferror(fp) || fflush(fp) != 0) {
        fprintf(stderr, "Certificate write failed.\n");
        if (out_path) {
            (void)fclose(fp);
        }
        return 1;
    }
    if (out_path) {
        if (fclose(fp) != 0) {
            perror("fclose");
            return 1;
        }
    }
    return 0;
}
