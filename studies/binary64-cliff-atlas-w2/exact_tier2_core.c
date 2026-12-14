/*
 * Pure ISO C11 Zero-Float Exact Tier-2 Certification Core.
 *
 * Implements 12288-bit fixed-width signed BigInt, Stein binary GCD, exact
 * reduced Rationals, streaming FIPS 180-4 SHA-256, exact IEEE-754 binary64
 * bit-level dyadic unpacking, block-LDL^T (1x1 D1 and 2x2 hyperbolic B2),
 * Faddeev-LeVerrier + primitive integer Sturm-Habicht spectral inertia and
 * orbital polynomial root counting, exact 2-bus AC-PF nose certification,
 * and sparse DC M-matrix / rank-1 Kron corridor certification.
 */

#include "exact_tier2_core.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ========================================================================= */
/* Fail-closed error reporting                                               */
/* ========================================================================= */

void t2_fail(const char *msg) {
    fprintf(stderr, "TIER2_FAIL: %s\n", msg);
    exit(1);
}

void t2_fail_case(const char *cid, const char *msg) {
    fprintf(stderr, "TIER2_FAIL [%s]: %s\n", cid, msg);
    exit(1);
}

/* ========================================================================= */
/* Streaming FIPS 180-4 SHA-256                                              */
/* ========================================================================= */

static const uint32_t T2_SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static uint32_t t2_rotr32(uint32_t x, unsigned int n) {
    return (x >> n) | (x << (32u - n));
}

static void t2_sha256_compress(Sha256Ctx *ctx, const uint8_t blk[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)blk[4 * i] << 24) |
               ((uint32_t)blk[4 * i + 1] << 16) |
               ((uint32_t)blk[4 * i + 2] << 8) |
               ((uint32_t)blk[4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = t2_rotr32(w[i - 15], 7u) ^ t2_rotr32(w[i - 15], 18u) ^ (w[i - 15] >> 3);
        uint32_t s1 = t2_rotr32(w[i - 2], 17u) ^ t2_rotr32(w[i - 2], 19u) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = t2_rotr32(e, 6u) ^ t2_rotr32(e, 11u) ^ t2_rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + T2_SHA256_K[i] + w[i];
        uint32_t S0 = t2_rotr32(a, 2u) ^ t2_rotr32(a, 13u) ^ t2_rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

void t2_sha256_init(Sha256Ctx *ctx) {
    ctx->h[0] = 0x6a09e667u; ctx->h[1] = 0xbb67ae85u;
    ctx->h[2] = 0x3c6ef372u; ctx->h[3] = 0xa54ff53au;
    ctx->h[4] = 0x510e527fu; ctx->h[5] = 0x9b05688cu;
    ctx->h[6] = 0x1f83d9abu; ctx->h[7] = 0x5be0cd19u;
    ctx->total_len = 0;
    ctx->buf_len = 0;
}

void t2_sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t len) {
    ctx->total_len += (uint64_t)len;
    size_t pos = 0;
    if (ctx->buf_len > 0) {
        size_t take = 64 - ctx->buf_len;
        if (take > len) {
            take = len;
        }
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        pos += take;
        if (ctx->buf_len == 64) {
            t2_sha256_compress(ctx, ctx->buf);
            ctx->buf_len = 0;
        }
    }
    while (len - pos >= 64) {
        t2_sha256_compress(ctx, data + pos);
        pos += 64;
    }
    if (pos < len) {
        size_t rem = len - pos;
        memcpy(ctx->buf, data + pos, rem);
        ctx->buf_len = rem;
    }
}

void t2_sha256_final_hex(Sha256Ctx *ctx, char out_hex[65]) {
    uint64_t bit_len = ctx->total_len * 8u;
    ctx->buf[ctx->buf_len++] = 0x80u;
    if (ctx->buf_len > 56) {
        while (ctx->buf_len < 64) {
            ctx->buf[ctx->buf_len++] = 0u;
        }
        t2_sha256_compress(ctx, ctx->buf);
        ctx->buf_len = 0;
    }
    while (ctx->buf_len < 56) {
        ctx->buf[ctx->buf_len++] = 0u;
    }
    for (int i = 0; i < 8; ++i) {
        ctx->buf[56 + i] = (uint8_t)((bit_len >> (56 - 8 * i)) & 0xffu);
    }
    t2_sha256_compress(ctx, ctx->buf);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        uint32_t v = ctx->h[i];
        for (int j = 0; j < 8; ++j) {
            out_hex[8 * i + j] = HEX[(v >> (28 - 4 * j)) & 0xfu];
        }
    }
    out_hex[64] = '\0';
}

/* ========================================================================= */
/* 12288-bit Signed BigInt Arithmetic                                        */
/* ========================================================================= */

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0u) {
        a->len--;
    }
    if (a->len == 0) {
        a->sign = 0;
    }
}

void bi_zero(BigInt *a) {
    a->sign = 0;
    a->len = 0;
}

void bi_from_u64(BigInt *a, uint64_t v) {
    if (v == 0u) {
        bi_zero(a);
        return;
    }
    a->sign = 1;
    a->d[0] = (uint32_t)(v & 0xffffffffu);
    uint32_t hi = (uint32_t)(v >> 32);
    if (hi != 0u) {
        a->d[1] = hi;
        a->len = 2;
    } else {
        a->len = 1;
    }
}

void bi_from_i64(BigInt *a, int64_t v) {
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
    a->d[0] = (uint32_t)(mag & 0xffffffffu);
    uint32_t hi = (uint32_t)(mag >> 32);
    if (hi != 0u) {
        a->d[1] = hi;
        a->len = 2;
    } else {
        a->len = 1;
    }
}

int bi_is_zero(const BigInt *a) {
    return a->sign == 0;
}

int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) {
        return (a->len < b->len) ? -1 : 1;
    }
    for (int i = a->len - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) {
            return (a->d[i] < b->d[i]) ? -1 : 1;
        }
    }
    return 0;
}

int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) {
        return (a->sign < b->sign) ? -1 : 1;
    }
    if (a->sign == 0) {
        return 0;
    }
    int c = bi_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

void bi_neg(BigInt *a) {
    a->sign = -a->sign;
}

static void bi_add_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    int n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0;
    for (int i = 0; i < n; ++i) {
        uint64_t av = (i < a->len) ? a->d[i] : 0u;
        uint64_t bv = (i < b->len) ? b->d[i] : 0u;
        uint64_t s = av + bv + carry;
        out->d[i] = (uint32_t)(s & 0xffffffffu);
        carry = s >> 32;
    }
    if (carry != 0u) {
        if (n >= T2_BI_LIMBS) {
            t2_fail("BigInt addition overflow");
        }
        out->d[n++] = (uint32_t)carry;
    }
    out->len = n;
    bi_norm(out);
}

static void bi_sub_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    /* Assumes |a| >= |b| */
    uint64_t borrow = 0;
    for (int i = 0; i < a->len; ++i) {
        uint64_t av = a->d[i];
        uint64_t bv = (i < b->len) ? b->d[i] : 0u;
        uint64_t sub = bv + borrow;
        if (av >= sub) {
            out->d[i] = (uint32_t)(av - sub);
            borrow = 0;
        } else {
            out->d[i] = (uint32_t)(((uint64_t)1u << 32) + av - sub);
            borrow = 1;
        }
    }
    out->len = a->len;
    bi_norm(out);
}

static void bi_copy_active(BigInt *dst, const BigInt *src) {
    if (dst == src) {
        return;
    }
    dst->sign = src->sign;
    dst->len = src->len;
    if (src->len > 0) {
        memcpy(dst->d, src->d, (size_t)src->len * sizeof(uint32_t));
    }
}

void bi_add(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt res;
    if (a->sign == 0) {
        bi_copy_active(out, b);
        return;
    }
    if (b->sign == 0) {
        bi_copy_active(out, a);
        return;
    }
    if (a->sign == b->sign) {
        bi_add_abs(&res, a, b);
        res.sign = (res.len > 0) ? a->sign : 0;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_zero(&res);
        } else if (c > 0) {
            bi_sub_abs(&res, a, b);
            res.sign = a->sign;
        } else {
            bi_sub_abs(&res, b, a);
            res.sign = b->sign;
        }
    }
    bi_copy_active(out, &res);
}

void bi_sub(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt nb;
    bi_copy_active(&nb, b);
    bi_neg(&nb);
    bi_add(out, a, &nb);
}

void bi_mul(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_zero(out);
        return;
    }
    int n = a->len + b->len;
    if (n > T2_BI_LIMBS + 1) {
        t2_fail("BigInt multiplication overflow");
    }
    int cap = (n + 1 <= T2_BI_LIMBS + 2) ? (n + 1) : (T2_BI_LIMBS + 2);
    uint32_t tmp[T2_BI_LIMBS + 2];
    memset(tmp, 0, (size_t)cap * sizeof(uint32_t));
    for (int i = 0; i < a->len; ++i) {
        uint64_t carry = 0;
        uint64_t av = a->d[i];
        for (int j = 0; j < b->len; ++j) {
            uint64_t prod = av * (uint64_t)b->d[j] + (uint64_t)tmp[i + j] + carry;
            tmp[i + j] = (uint32_t)(prod & 0xffffffffu);
            carry = prod >> 32;
        }
        int k = i + b->len;
        while (carry != 0u) {
            if (k >= cap) {
                t2_fail("BigInt mul carry overflow");
            }
            uint64_t s = (uint64_t)tmp[k] + carry;
            tmp[k] = (uint32_t)(s & 0xffffffffu);
            carry = s >> 32;
            k++;
        }
    }
    int top = cap;
    while (top > 0 && tmp[top - 1] == 0u) {
        top--;
    }
    if (top > T2_BI_LIMBS) {
        t2_fail("BigInt multiplication exceeds 12288 bits");
    }
    int res_sign = (top > 0) ? (a->sign * b->sign) : 0;
    out->len = top;
    out->sign = res_sign;
    if (top > 0) {
        memcpy(out->d, tmp, (size_t)top * sizeof(uint32_t));
    }
}

static int bi_bit_len(const BigInt *a) {
    if (a->len == 0) {
        return 0;
    }
    uint32_t top = a->d[a->len - 1];
    int b = 0;
    while (top != 0u) {
        top >>= 1;
        b++;
    }
    return (a->len - 1) * 32 + b;
}

static int bi_ctz(const BigInt *a) {
    if (a->len == 0) {
        return 0;
    }
    int i = 0;
    while (i < a->len && a->d[i] == 0u) {
        i++;
    }
    uint32_t v = a->d[i];
    int b = 0;
    while ((v & 1u) == 0u) {
        v >>= 1;
        b++;
    }
    return i * 32 + b;
}

void bi_shl(BigInt *out, const BigInt *a, int bits) {
    if (a->sign == 0 || bits == 0) {
        *out = *a;
        return;
    }
    if (bits < 0) {
        bi_shr(out, a, -bits);
        return;
    }
    int wshift = bits / 32;
    int bshift = bits % 32;
    int new_len = a->len + wshift + (bshift > 0 ? 1 : 0);
    if (new_len > T2_BI_LIMBS + 1) {
        t2_fail("BigInt shl overflow");
    }
    BigInt res;
    bi_zero(&res);
    uint32_t carry = 0;
    for (int i = 0; i < a->len; ++i) {
        uint32_t v = a->d[i];
        uint32_t lo = (bshift == 0) ? v : ((v << bshift) | carry);
        carry = (bshift == 0) ? 0u : (v >> (32 - bshift));
        if (i + wshift >= T2_BI_LIMBS) {
            if (lo != 0u) {
                t2_fail("BigInt shl exceeds limbs");
            }
        } else {
            res.d[i + wshift] = lo;
        }
    }
    int top = a->len + wshift;
    if (carry != 0u) {
        if (top >= T2_BI_LIMBS) {
            t2_fail("BigInt shl carry exceeds limbs");
        }
        res.d[top++] = carry;
    }
    for (int i = 0; i < wshift && i < T2_BI_LIMBS; ++i) {
        res.d[i] = 0u;
    }
    res.len = (top > T2_BI_LIMBS) ? T2_BI_LIMBS : top;
    res.sign = a->sign;
    bi_norm(&res);
    *out = res;
}

void bi_shr(BigInt *out, const BigInt *a, int bits) {
    if (a->sign == 0 || bits == 0) {
        *out = *a;
        return;
    }
    int wshift = bits / 32;
    int bshift = bits % 32;
    if (wshift >= a->len) {
        bi_zero(out);
        return;
    }
    BigInt res;
    int n = a->len - wshift;
    for (int i = 0; i < n; ++i) {
        uint32_t lo = a->d[i + wshift] >> bshift;
        uint32_t hi = (bshift > 0 && i + wshift + 1 < a->len)
                          ? (a->d[i + wshift + 1] << (32 - bshift))
                          : 0u;
        res.d[i] = lo | hi;
    }
    res.len = n;
    res.sign = a->sign;
    bi_norm(&res);
    *out = res;
}

static void bi_mul_u32(BigInt *out, const BigInt *a, uint32_t m) {
    if (a->sign == 0 || m == 0u) {
        bi_zero(out);
        return;
    }
    BigInt res;
    uint64_t carry = 0;
    for (int i = 0; i < a->len; ++i) {
        uint64_t p = (uint64_t)a->d[i] * (uint64_t)m + carry;
        res.d[i] = (uint32_t)(p & 0xffffffffu);
        carry = p >> 32;
    }
    int n = a->len;
    if (carry != 0u) {
        if (n >= T2_BI_LIMBS) {
            t2_fail("BigInt mul_u32 overflow");
        }
        res.d[n++] = (uint32_t)carry;
    }
    res.len = n;
    res.sign = a->sign;
    *out = res;
}

static void bi_add_u32(BigInt *a, uint32_t v) {
    if (v == 0u) {
        return;
    }
    if (a->sign == 0) {
        bi_from_u64(a, v);
        return;
    }
    uint64_t carry = v;
    for (int i = 0; i < a->len && carry != 0u; ++i) {
        uint64_t s = (uint64_t)a->d[i] + carry;
        a->d[i] = (uint32_t)(s & 0xffffffffu);
        carry = s >> 32;
    }
    if (carry != 0u) {
        if (a->len >= T2_BI_LIMBS) {
            t2_fail("BigInt add_u32 overflow");
        }
        a->d[a->len++] = (uint32_t)carry;
    }
}

static void bi_divmod_u32(BigInt *q_out, uint32_t *r_out, const BigInt *a, uint32_t d) {
    if (d == 0u) {
        t2_fail("BigInt divmod_u32 by zero");
    }
    BigInt q;
    bi_zero(&q);
    uint64_t rem = 0;
    for (int i = a->len - 1; i >= 0; --i) {
        uint64_t cur = (rem << 32) | (uint64_t)a->d[i];
        q.d[i] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    q.len = a->len;
    q.sign = a->sign;
    bi_norm(&q);
    if (q_out != NULL) {
        *q_out = q;
    }
    if (r_out != NULL) {
        *r_out = (uint32_t)rem;
    }
}

void bi_divmod(BigInt *q_out, BigInt *r_out, const BigInt *a, const BigInt *b) {
    if (b->sign == 0) {
        t2_fail("BigInt division by zero");
    }
    if (a->sign == 0) {
        if (q_out != NULL) bi_zero(q_out);
        if (r_out != NULL) bi_zero(r_out);
        return;
    }
    int cmp = bi_cmp_abs(a, b);
    if (cmp < 0) {
        if (q_out != NULL) bi_zero(q_out);
        if (r_out != NULL) *r_out = *a;
        return;
    }
    if (b->len == 1) {
        uint32_t rem32 = 0;
        BigInt q;
        bi_divmod_u32(&q, &rem32, a, b->d[0]);
        if (q_out != NULL) {
            q.sign = (q.len > 0) ? (a->sign * b->sign) : 0;
            *q_out = q;
        }
        if (r_out != NULL) {
            bi_from_u64(r_out, rem32);
            if (r_out->len > 0) {
                r_out->sign = a->sign;
            }
        }
        return;
    }
    /* Fast bit-aligned long division on magnitudes */
    BigInt rem = *a;
    rem.sign = 1;
    BigInt div = *b;
    div.sign = 1;
    BigInt q;
    bi_zero(&q);

    int shift = bi_bit_len(&rem) - bi_bit_len(&div);
    BigInt shifted;
    bi_shl(&shifted, &div, shift);

    for (int s = shift; s >= 0; --s) {
        if (bi_cmp_abs(&rem, &shifted) >= 0) {
            bi_sub_abs(&rem, &rem, &shifted);
            int w = s / 32;
            int bit = s % 32;
            while (q.len <= w) {
                q.d[q.len++] = 0u;
            }
            q.d[w] |= ((uint32_t)1u << bit);
        }
        if (s > 0) {
            bi_shr(&shifted, &shifted, 1);
        }
    }
    q.sign = (q.len > 0) ? (a->sign * b->sign) : 0;
    bi_norm(&q);
    rem.sign = (rem.len > 0) ? a->sign : 0;
    bi_norm(&rem);
    if (q_out != NULL) *q_out = q;
    if (r_out != NULL) *r_out = rem;
}

void bi_gcd(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) {
        *out = *b;
        if (out->len > 0) out->sign = 1;
        return;
    }
    if (b->sign == 0) {
        *out = *a;
        if (out->len > 0) out->sign = 1;
        return;
    }
    /* Fast path for <= 64-bit operands */
    if (a->len <= 2 && b->len <= 2) {
        uint64_t ua = (uint64_t)a->d[0] | ((a->len == 2) ? ((uint64_t)a->d[1] << 32) : 0u);
        uint64_t ub = (uint64_t)b->d[0] | ((b->len == 2) ? ((uint64_t)b->d[1] << 32) : 0u);
        while (ub != 0u) {
            uint64_t t = ua % ub;
            ua = ub;
            ub = t;
        }
        bi_from_u64(out, ua);
        return;
    }
    /* Stein binary GCD */
    BigInt u = *a; u.sign = 1;
    BigInt v = *b; v.sign = 1;
    int cu = bi_ctz(&u);
    int cv = bi_ctz(&v);
    int k = (cu < cv) ? cu : cv;
    bi_shr(&u, &u, cu);
    bi_shr(&v, &v, cv);
    for (;;) {
        int c = bi_cmp_abs(&u, &v);
        if (c == 0) {
            break;
        }
        if (c > 0) {
            bi_sub_abs(&u, &u, &v);
            bi_shr(&u, &u, bi_ctz(&u));
        } else {
            bi_sub_abs(&v, &v, &u);
            bi_shr(&v, &v, bi_ctz(&v));
        }
    }
    bi_shl(out, &u, k);
    if (out->len > 0) out->sign = 1;
}

int bi_parse_dec(BigInt *out, const char *s) {
    if (s == NULL || *s == '\0') {
        return 0;
    }
    int sign = 1;
    if (*s == '-') {
        sign = -1;
        s++;
    } else if (*s == '+') {
        s++;
    }
    if (*s < '0' || *s > '9') {
        return 0;
    }
    bi_zero(out);
    while (*s != '\0') {
        if (*s < '0' || *s > '9') {
            return 0;
        }
        uint32_t chunk = 0;
        uint32_t mult = 1;
        for (int k = 0; k < 9 && *s >= '0' && *s <= '9'; ++k, ++s) {
            chunk = chunk * 10u + (uint32_t)(*s - '0');
            mult *= 10u;
        }
        bi_mul_u32(out, out, mult);
        bi_add_u32(out, chunk);
    }
    if (out->len > 0) {
        out->sign = sign;
    }
    return 1;
}

/* ========================================================================= */
/* Exact Reduced Rational Arithmetic                                         */
/* ========================================================================= */

void rat_zero(Rat *r) {
    bi_zero(&r->num);
    bi_from_i64(&r->den, 1);
}

void rat_from_i64(Rat *r, int64_t v) {
    bi_from_i64(&r->num, v);
    bi_from_i64(&r->den, 1);
}

void rat_reduce(Rat *r) {
    if (r->den.sign == 0) {
        t2_fail("Zero denominator in Rat");
    }
    if (r->den.sign < 0) {
        bi_neg(&r->num);
        bi_neg(&r->den);
    }
    if (r->num.sign == 0) {
        bi_from_i64(&r->den, 1);
        return;
    }
    if (r->den.len == 1 && r->den.d[0] == 1u) {
        return;
    }
    BigInt g;
    bi_gcd(&g, &r->num, &r->den);
    if (!(g.len == 1 && g.d[0] == 1u)) {
        BigInt qn, qd;
        bi_divmod(&qn, NULL, &r->num, &g);
        bi_divmod(&qd, NULL, &r->den, &g);
        r->num = qn;
        r->den = qd;
    }
}

void rat_from_bi(Rat *r, const BigInt *num, const BigInt *den) {
    r->num = *num;
    r->den = *den;
    rat_reduce(r);
}

void rat_add(Rat *out, const Rat *a, const Rat *b) {
    if (a->num.sign == 0) {
        *out = *b;
        return;
    }
    if (b->num.sign == 0) {
        *out = *a;
        return;
    }
    BigInt t1, t2, num, den;
    bi_mul(&t1, &a->num, &b->den);
    bi_mul(&t2, &b->num, &a->den);
    bi_add(&num, &t1, &t2);
    bi_mul(&den, &a->den, &b->den);
    out->num = num;
    out->den = den;
    rat_reduce(out);
}

void rat_sub(Rat *out, const Rat *a, const Rat *b) {
    Rat nb = *b;
    bi_neg(&nb.num);
    rat_add(out, a, &nb);
}

void rat_mul(Rat *out, const Rat *a, const Rat *b) {
    if (a->num.sign == 0 || b->num.sign == 0) {
        rat_zero(out);
        return;
    }
    BigInt num, den;
    bi_mul(&num, &a->num, &b->num);
    bi_mul(&den, &a->den, &b->den);
    out->num = num;
    out->den = den;
    rat_reduce(out);
}

void rat_div(Rat *out, const Rat *a, const Rat *b) {
    if (b->num.sign == 0) {
        t2_fail("Rat division by zero");
    }
    if (a->num.sign == 0) {
        rat_zero(out);
        return;
    }
    BigInt num, den;
    bi_mul(&num, &a->num, &b->den);
    bi_mul(&den, &a->den, &b->num);
    out->num = num;
    out->den = den;
    rat_reduce(out);
}

int rat_cmp(const Rat *a, const Rat *b) {
    if (a->num.sign != b->num.sign) {
        return (a->num.sign < b->num.sign) ? -1 : 1;
    }
    if (a->num.sign == 0) {
        return 0;
    }
    BigInt lhs, rhs;
    bi_mul(&lhs, &a->num, &b->den);
    bi_mul(&rhs, &b->num, &a->den);
    return bi_cmp(&lhs, &rhs);
}

int rat_parse(Rat *out, const char *tok) {
    if (tok == NULL || *tok == '\0') {
        return 0;
    }
    const char *slash = strchr(tok, '/');
    if (slash == NULL) {
        if (!bi_parse_dec(&out->num, tok)) {
            return 0;
        }
        bi_from_i64(&out->den, 1);
        return 1;
    }
    char nbuf[1600];
    size_t nlen = (size_t)(slash - tok);
    if (nlen == 0 || nlen >= sizeof(nbuf)) {
        return 0;
    }
    memcpy(nbuf, tok, nlen);
    nbuf[nlen] = '\0';
    if (!bi_parse_dec(&out->num, nbuf)) {
        return 0;
    }
    if (!bi_parse_dec(&out->den, slash + 1)) {
        return 0;
    }
    if (out->den.sign <= 0) {
        return 0;
    }
    rat_reduce(out);
    return 1;
}

/* ========================================================================= */
/* Exact IEEE-754 Binary64 Representability & Bit-Level Unpacking            */
/* ========================================================================= */

int t2_rat_is_exact_bin64(const Rat *r) {
    if (r->num.sign == 0) {
        return 1;
    }
    /* Check denominator is a pure power of 2 */
    int den_tz = bi_ctz(&r->den);
    int den_bl = bi_bit_len(&r->den);
    if (den_bl != den_tz + 1) {
        return 0;
    }
    BigInt num_abs = r->num;
    num_abs.sign = 1;
    int num_tz = bi_ctz(&num_abs);
    BigInt odd_sig;
    bi_shr(&odd_sig, &num_abs, num_tz);
    int sig_bits = bi_bit_len(&odd_sig);
    if (sig_bits > 53) {
        return 0;
    }
    int exp_lsb = num_tz - den_tz;
    int exp_msb = exp_lsb + sig_bits - 1;
    if (exp_msb >= -1022 && exp_msb <= 1023) {
        return 1;
    }
    if (exp_msb < -1022 && exp_lsb >= -1074) {
        return 1;
    }
    return 0;
}

int t2_bin64_bits_to_rat(uint64_t bits, Rat *out) {
    uint64_t sign_bit = (bits >> 63) & 1u;
    uint64_t exp_raw = (bits >> 52) & 0x7ffu;
    uint64_t frac = bits & 0x000fffffffffffffu;

    if (exp_raw == 0x7ffu) {
        return 0; /* Reject NaN / Inf fail-closed */
    }
    if (exp_raw == 0u && frac == 0u) {
        rat_zero(out);
        return 1;
    }
    uint64_t mant;
    int exp2;
    if (exp_raw == 0u) {
        mant = frac;
        exp2 = -1074;
    } else {
        mant = ((uint64_t)1u << 52) | frac;
        exp2 = (int)exp_raw - 1023 - 52;
    }
    while ((mant & 1u) == 0u) {
        mant >>= 1;
        exp2++;
    }
    bi_from_u64(&out->num, mant);
    if (sign_bit != 0u) {
        out->num.sign = -1;
    }
    if (exp2 >= 0) {
        if (exp2 > 1100) {
            return 0;
        }
        bi_shl(&out->num, &out->num, exp2);
        bi_from_i64(&out->den, 1);
    } else {
        int s = -exp2;
        if (s > 1100) {
            return 0;
        }
        BigInt one;
        bi_from_i64(&one, 1);
        bi_shl(&out->den, &one, s);
    }
    return 1;
}

/* ========================================================================= */
/* Tier-2 Oracle 1: Symmetric Block-LDL^T (1x1 D1 and 2x2 Hyperbolic B2)     */
/* ========================================================================= */

int t2_sym_inertia_ldlt(int n, const Rat *A, int stride, Inertia *out) {
    if (n <= 0 || n > T2_MAX_DENSE_N || stride < n) {
        return 0;
    }
    static Rat W[T2_MAX_DENSE_N][T2_MAX_DENSE_N];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            W[i][j] = A[i * stride + j];
        }
    }
    /* Verify symmetry */
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (rat_cmp(&W[i][j], &W[j][i]) != 0) {
                return 0;
            }
        }
    }

    int n_pos = 0, n_zero = 0, n_neg = 0;
    int k = 0;
    while (k < n) {
        /* Try 1x1 diagonal pivot first */
        int piv = -1;
        for (int i = k; i < n; ++i) {
            if (W[i][i].num.sign != 0) {
                piv = i;
                break;
            }
        }
        if (piv != -1) {
            if (piv != k) {
                for (int j = 0; j < n; ++j) {
                    Rat t = W[k][j]; W[k][j] = W[piv][j]; W[piv][j] = t;
                }
                for (int i = 0; i < n; ++i) {
                    Rat t = W[i][k]; W[i][k] = W[i][piv]; W[i][piv] = t;
                }
            }
            Rat d = W[k][k];
            if (d.num.sign > 0) n_pos++;
            else n_neg++;
            for (int i = k + 1; i < n; ++i) {
                if (W[i][k].num.sign == 0) {
                    continue;
                }
                Rat mult;
                rat_div(&mult, &W[i][k], &d);
                for (int j = i; j < n; ++j) {
                    if (W[k][j].num.sign == 0) {
                        continue;
                    }
                    Rat prod;
                    rat_mul(&prod, &mult, &W[k][j]);
                    rat_sub(&W[i][j], &W[i][j], &prod);
                    if (i != j) {
                        W[j][i] = W[i][j];
                    }
                }
            }
            k += 1;
            continue;
        }
        /* All remaining diagonals are 0: look for nonzero off-diagonal (2x2 B2) */
        int p1 = -1, p2 = -1;
        for (int i = k; i < n && p1 == -1; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (W[i][j].num.sign != 0) {
                    p1 = i;
                    p2 = j;
                    break;
                }
            }
        }
        if (p1 == -1) {
            /* Remainder is identically zero */
            n_zero += (n - k);
            break;
        }
        /* Swap p1 -> k, p2 -> k+1 */
        if (p1 != k) {
            for (int j = 0; j < n; ++j) {
                Rat t = W[k][j]; W[k][j] = W[p1][j]; W[p1][j] = t;
            }
            for (int i = 0; i < n; ++i) {
                Rat t = W[i][k]; W[i][k] = W[i][p1]; W[i][p1] = t;
            }
            if (p2 == k) p2 = p1;
        }
        if (p2 != k + 1) {
            for (int j = 0; j < n; ++j) {
                Rat t = W[k + 1][j]; W[k + 1][j] = W[p2][j]; W[p2][j] = t;
            }
            for (int i = 0; i < n; ++i) {
                Rat t = W[i][k + 1]; W[i][k + 1] = W[i][p2]; W[i][p2] = t;
            }
        }
        /* 2x2 block is [[0, b], [b, 0]] with b != 0 -> inertia (1, 0, 1) */
        Rat b = W[k][k + 1];
        n_pos++;
        n_neg++;
        /* Inverse of [[0, b], [b, 0]] is [[0, 1/b], [1/b, 0]] */
        for (int i = k + 2; i < n; ++i) {
            Rat u0 = W[i][k];
            Rat u1 = W[i][k + 1];
            if (u0.num.sign == 0 && u1.num.sign == 0) {
                continue;
            }
            Rat c0, c1;
            rat_div(&c0, &u1, &b);
            rat_div(&c1, &u0, &b);
            for (int j = i; j < n; ++j) {
                Rat v0 = W[k][j];
                Rat v1 = W[k + 1][j];
                if (v0.num.sign == 0 && v1.num.sign == 0) {
                    continue;
                }
                Rat t0, t1, corr;
                rat_mul(&t0, &c0, &v0);
                rat_mul(&t1, &c1, &v1);
                rat_add(&corr, &t0, &t1);
                rat_sub(&W[i][j], &W[i][j], &corr);
                if (i != j) {
                    W[j][i] = W[i][j];
                }
            }
        }
        k += 2;
    }
    out->n_pos = n_pos;
    out->n_zero = n_zero;
    out->n_neg = n_neg;
    return 1;
}

/* ========================================================================= */
/* Primitive Integer Polynomials & Sturm-Habicht Root Counter                */
/* ========================================================================= */

typedef struct {
    int deg;
    BigInt c[T2_MAX_DEG + 1]; /* c[0] + c[1]*x + ... + c[deg]*x^deg */
} PolyZ;

static void poly_norm(PolyZ *p) {
    while (p->deg > 0 && bi_is_zero(&p->c[p->deg])) {
        p->deg--;
    }
}

static void poly_prim_pos(PolyZ *p) {
    poly_norm(p);
    if (p->deg == 0 && bi_is_zero(&p->c[0])) {
        return;
    }
    BigInt g;
    bi_zero(&g);
    for (int i = 0; i <= p->deg; ++i) {
        if (!bi_is_zero(&p->c[i])) {
            bi_gcd(&g, &g, &p->c[i]);
        }
    }
    if (g.sign > 0 && !(g.len == 1 && g.d[0] == 1u)) {
        for (int i = 0; i <= p->deg; ++i) {
            if (!bi_is_zero(&p->c[i])) {
                bi_divmod(&p->c[i], NULL, &p->c[i], &g);
            }
        }
    }
}

static void poly_deriv(PolyZ *out, const PolyZ *p) {
    if (p->deg <= 0) {
        out->deg = 0;
        bi_zero(&out->c[0]);
        return;
    }
    out->deg = p->deg - 1;
    for (int i = 1; i <= p->deg; ++i) {
        BigInt m;
        bi_from_i64(&m, i);
        bi_mul(&out->c[i - 1], &p->c[i], &m);
    }
    poly_norm(out);
}

/* Positive-leading pseudo-remainder: s * A = Q * B + R with s > 0, preserves sign! */
static void poly_prem_pos(PolyZ *rem_out, const PolyZ *a, const PolyZ *b) {
    PolyZ r = *a;
    poly_norm(&r);
    if (b->deg == 0 && bi_is_zero(&b->c[0])) {
        t2_fail("Polynomial pseudo-remainder by zero");
    }
    BigInt lc_b = b->c[b->deg];
    BigInt scale_lc = lc_b;
    int flip_lc = (lc_b.sign < 0);
    if (flip_lc) {
        bi_neg(&scale_lc);
    }
    while (r.deg >= b->deg && !(r.deg == 0 && bi_is_zero(&r.c[0]))) {
        int shift = r.deg - b->deg;
        BigInt lc_r = r.c[r.deg];
        /* Multiply r by |lc_b| > 0 so sign of r is strictly preserved */
        for (int i = 0; i <= r.deg; ++i) {
            bi_mul(&r.c[i], &r.c[i], &scale_lc);
        }
        /* Subtract (lc_r * sign(lc_b)) * x^shift * b */
        BigInt factor = lc_r;
        if (flip_lc) {
            bi_neg(&factor);
        }
        for (int i = 0; i <= b->deg; ++i) {
            BigInt prod;
            bi_mul(&prod, &factor, &b->c[i]);
            bi_sub(&r.c[i + shift], &r.c[i + shift], &prod);
        }
        poly_prim_pos(&r);
    }
    poly_prim_pos(&r);
    *rem_out = r;
}

static void poly_gcd_prim(PolyZ *out, const PolyZ *a, const PolyZ *b) {
    PolyZ u = *a, v = *b;
    poly_prim_pos(&u);
    poly_prim_pos(&v);
    while (!(v.deg == 0 && bi_is_zero(&v.c[0]))) {
        PolyZ r;
        poly_prem_pos(&r, &u, &v);
        u = v;
        v = r;
    }
    poly_prim_pos(&u);
    if (u.c[u.deg].sign < 0) {
        for (int i = 0; i <= u.deg; ++i) bi_neg(&u.c[i]);
    }
    *out = u;
}

/* Exact polynomial division over Z (assuming b divides a over Q; scales a positively if needed) */
static void poly_exact_div_prim(PolyZ *q_out, const PolyZ *a, const PolyZ *b) {
    PolyZ r = *a;
    poly_norm(&r);
    PolyZ q;
    q.deg = r.deg - b->deg;
    for (int i = 0; i <= T2_MAX_DEG; ++i) bi_zero(&q.c[i]);
    BigInt lc_b = b->c[b->deg];
    BigInt abs_lc_b = lc_b;
    if (abs_lc_b.sign < 0) bi_neg(&abs_lc_b);

    for (int shift = r.deg - b->deg; shift >= 0; --shift) {
        BigInt lc_r = r.c[b->deg + shift];
        /* Scale q and r by |lc_b| > 0 */
        for (int i = 0; i <= q.deg; ++i) bi_mul(&q.c[i], &q.c[i], &abs_lc_b);
        for (int i = 0; i <= r.deg; ++i) bi_mul(&r.c[i], &r.c[i], &abs_lc_b);
        BigInt qterm = lc_r;
        if (lc_b.sign < 0) bi_neg(&qterm);
        q.c[shift] = qterm;
        for (int i = 0; i <= b->deg; ++i) {
            BigInt prod;
            bi_mul(&prod, &qterm, &b->c[i]);
            bi_sub(&r.c[i + shift], &r.c[i + shift], &prod);
        }
    }
    poly_norm(&r);
    if (!(r.deg == 0 && bi_is_zero(&r.c[0]))) {
        t2_fail("Non-zero remainder in poly_exact_div_prim");
    }
    poly_prim_pos(&q);
    *q_out = q;
}

static int poly_eval_sign_internal(const PolyZ *p, const Rat *x) {
    /* Evaluate p(n/d) * d^deg = sum_{k=0}^deg c[k] * n^k * d^(deg-k) since d > 0 */
    if (p->deg == 0) {
        return p->c[0].sign;
    }
    BigInt d_pow[T2_MAX_DEG + 1];
    BigInt n_pow[T2_MAX_DEG + 1];
    bi_from_i64(&d_pow[0], 1);
    bi_from_i64(&n_pow[0], 1);
    for (int i = 1; i <= p->deg; ++i) {
        bi_mul(&d_pow[i], &d_pow[i - 1], &x->den);
        bi_mul(&n_pow[i], &n_pow[i - 1], &x->num);
    }
    BigInt acc;
    bi_zero(&acc);
    for (int k = 0; k <= p->deg; ++k) {
        if (bi_is_zero(&p->c[k])) continue;
        BigInt t1, t2;
        bi_mul(&t1, &p->c[k], &n_pow[k]);
        bi_mul(&t2, &t1, &d_pow[p->deg - k]);
        bi_add(&acc, &acc, &t2);
    }
    return acc.sign;
}

int t2_poly_eval_sign_rat(int deg, const BigInt coeff[T2_MAX_DEG + 1], const Rat *x) {
    if (deg < 0 || deg > T2_MAX_DEG) {
        t2_fail("Polynomial degree out of bounds");
    }
    PolyZ p;
    p.deg = deg;
    for (int i = 0; i <= deg; ++i) p.c[i] = coeff[i];
    poly_norm(&p);
    return poly_eval_sign_internal(&p, x);
}

static int sturm_variations(int m, const int *signs) {
    int var = 0;
    int prev = 0;
    for (int i = 0; i < m; ++i) {
        if (signs[i] == 0) continue;
        if (prev != 0 && signs[i] != prev) {
            var++;
        }
        prev = signs[i];
    }
    return var;
}

/* Count distinct real roots of square-free p in (lo, hi) where p(lo)!=0, p(hi)!=0 */
static int sturm_sqfree_open(const PolyZ *sf, const Rat *lo, const Rat *hi) {
    if (sf->deg <= 0) {
        return 0;
    }
    PolyZ chain[T2_MAX_DEG + 2];
    int m = 0;
    chain[m++] = *sf;
    poly_deriv(&chain[m], &chain[0]);
    poly_prim_pos(&chain[m]);
    m++;
    while (chain[m - 1].deg > 0) {
        PolyZ rem;
        poly_prem_pos(&rem, &chain[m - 2], &chain[m - 1]);
        if (rem.deg == 0 && bi_is_zero(&rem.c[0])) {
            break;
        }
        for (int i = 0; i <= rem.deg; ++i) bi_neg(&rem.c[i]);
        chain[m++] = rem;
    }
    int slo[T2_MAX_DEG + 2];
    int shi[T2_MAX_DEG + 2];
    for (int i = 0; i < m; ++i) {
        slo[i] = poly_eval_sign_internal(&chain[i], lo);
        shi[i] = poly_eval_sign_internal(&chain[i], hi);
    }
    return sturm_variations(m, slo) - sturm_variations(m, shi);
}

/* Count distinct real roots of sf on (0, +inf) or (-inf, 0) assuming sf(0) != 0 */
static int sturm_sqfree_halfline(const PolyZ *sf, int positive_side) {
    if (sf->deg <= 0) {
        return 0;
    }
    PolyZ chain[T2_MAX_DEG + 2];
    int m = 0;
    chain[m++] = *sf;
    poly_deriv(&chain[m], &chain[0]);
    poly_prim_pos(&chain[m]);
    m++;
    while (chain[m - 1].deg > 0) {
        PolyZ rem;
        poly_prem_pos(&rem, &chain[m - 2], &chain[m - 1]);
        if (rem.deg == 0 && bi_is_zero(&rem.c[0])) {
            break;
        }
        for (int i = 0; i <= rem.deg; ++i) bi_neg(&rem.c[i]);
        chain[m++] = rem;
    }
    int s0[T2_MAX_DEG + 2];
    int sinf[T2_MAX_DEG + 2];
    for (int i = 0; i < m; ++i) {
        s0[i] = chain[i].c[0].sign;
        int lcs = chain[i].c[chain[i].deg].sign;
        if (positive_side) {
            sinf[i] = lcs;
        } else {
            sinf[i] = (chain[i].deg & 1) ? -lcs : lcs;
        }
    }
    if (positive_side) {
        return sturm_variations(m, s0) - sturm_variations(m, sinf);
    }
    return sturm_variations(m, sinf) - sturm_variations(m, s0);
}

int t2_sturm_roots_open_interval(int deg, const BigInt coeff[T2_MAX_DEG + 1],
                                 const Rat *lo, const Rat *hi) {
    if (deg < 0 || deg > T2_MAX_DEG) {
        t2_fail("Polynomial degree out of bounds");
    }
    PolyZ p;
    p.deg = deg;
    for (int i = 0; i <= deg; ++i) p.c[i] = coeff[i];
    poly_prim_pos(&p);
    if (p.deg <= 0) {
        return 0;
    }
    /* Factor out any roots at lo and hi */
    PolyZ cur = p;
    while (cur.deg > 0 && poly_eval_sign_internal(&cur, lo) == 0) {
        PolyZ lin;
        lin.deg = 1;
        lin.c[0] = lo->num; bi_neg(&lin.c[0]);
        lin.c[1] = lo->den;
        poly_exact_div_prim(&cur, &cur, &lin);
    }
    while (cur.deg > 0 && poly_eval_sign_internal(&cur, hi) == 0) {
        PolyZ lin;
        lin.deg = 1;
        lin.c[0] = hi->num; bi_neg(&lin.c[0]);
        lin.c[1] = hi->den;
        poly_exact_div_prim(&cur, &cur, &lin);
    }
    if (cur.deg <= 0) {
        return 0;
    }
    /* Square-free part via gcd(cur, cur') */
    PolyZ dp, g, sf;
    poly_deriv(&dp, &cur);
    poly_gcd_prim(&g, &cur, &dp);
    if (g.deg > 0) {
        poly_exact_div_prim(&sf, &cur, &g);
    } else {
        sf = cur;
    }
    return sturm_sqfree_open(&sf, lo, hi);
}

int t2_orbital_certify_poly(int deg, const BigInt coeff[T2_MAX_DEG + 1],
                            const Rat *t0, const Rat *t1) {
    int s0 = t2_poly_eval_sign_rat(deg, coeff, t0);
    int s1 = t2_poly_eval_sign_rat(deg, coeff, t1);
    if (s0 <= 0 || s1 <= 0) {
        return VERDICT_UNSAFE_BREACH;
    }
    int n_roots = t2_sturm_roots_open_interval(deg, coeff, t0, t1);
    if (n_roots > 0) {
        return VERDICT_UNSAFE_BREACH;
    }
    return VERDICT_SAFE_CONTINUOUS_WINDOW;
}

int t2_orbital_certify_cov(const Rat r0[3], const Rat v0[3], const Rat c2[3],
                           const Rat *Sigma, const Rat *tau2,
                           const Rat *t0, const Rat *t1) {
    /* 1. Verify Sigma is strictly symmetric positive definite (3x3) */
    Inertia in_s;
    if (!t2_sym_inertia_ldlt(3, Sigma, 3, &in_s)) {
        return 0;
    }
    if (in_s.n_pos != 3 || in_s.n_zero != 0 || in_s.n_neg != 0) {
        return 0;
    }
    if (tau2->num.sign <= 0 || rat_cmp(t0, t1) >= 0) {
        return 0;
    }

    /* 2. Exact 3x3 adjugate adj(Sigma) and determinant det(Sigma) > 0 */
    Rat adj[3][3];
    for (int i = 0; i < 3; ++i) {
        int r1 = (i == 0) ? 1 : 0;
        int r2 = (i == 2) ? 1 : 2;
        for (int j = 0; j < 3; ++j) {
            int c1 = (j == 0) ? 1 : 0;
            int c2i = (j == 2) ? 1 : 2;
            Rat p1, p2, cof;
            rat_mul(&p1, &Sigma[r1 * 3 + c1], &Sigma[r2 * 3 + c2i]);
            rat_mul(&p2, &Sigma[r1 * 3 + c2i], &Sigma[r2 * 3 + c1]);
            rat_sub(&cof, &p1, &p2);
            if (((i + j) & 1) != 0) {
                bi_neg(&cof.num);
            }
            /* Symmetric Sigma -> adj[j][i] = cof(i,j) */
            adj[j][i] = cof;
        }
    }
    Rat det;
    rat_zero(&det);
    for (int j = 0; j < 3; ++j) {
        Rat term;
        rat_mul(&term, &Sigma[0 * 3 + j], &adj[0][j]);
        rat_add(&det, &det, &term);
    }
    if (det.num.sign <= 0) {
        return 0;
    }

    /* 3. Exact rational polynomial P(t) = r(t)^T adj(Sigma) r(t) - tau2 * det(Sigma) */
    Rat vec[3][3];
    for (int i = 0; i < 3; ++i) {
        vec[0][i] = r0[i];
        vec[1][i] = v0[i];
        vec[2][i] = c2[i];
    }
    Rat pc[5];
    for (int k = 0; k < 5; ++k) {
        rat_zero(&pc[k]);
    }
    for (int a = 0; a < 3; ++a) {
        for (int b = 0; b < 3; ++b) {
            int k = a + b;
            for (int i = 0; i < 3; ++i) {
                if (vec[a][i].num.sign == 0) continue;
                for (int j = 0; j < 3; ++j) {
                    if (vec[b][j].num.sign == 0 || adj[i][j].num.sign == 0) continue;
                    Rat t_ai, term;
                    rat_mul(&t_ai, &vec[a][i], &adj[i][j]);
                    rat_mul(&term, &t_ai, &vec[b][j]);
                    rat_add(&pc[k], &pc[k], &term);
                }
            }
        }
    }
    Rat td;
    rat_mul(&td, tau2, &det);
    rat_sub(&pc[0], &pc[0], &td);

    /* 4. Clear common positive denominator to obtain integer polynomial coeff[0..4] */
    BigInt lcm_d;
    bi_from_i64(&lcm_d, 1);
    for (int k = 0; k < 5; ++k) {
        BigInt g, q;
        bi_gcd(&g, &lcm_d, &pc[k].den);
        bi_divmod(&q, NULL, &pc[k].den, &g);
        bi_mul(&lcm_d, &lcm_d, &q);
    }
    BigInt coeff[T2_MAX_DEG + 1];
    for (int k = 0; k <= T2_MAX_DEG; ++k) {
        bi_zero(&coeff[k]);
    }
    int deg = 0;
    for (int k = 0; k < 5; ++k) {
        BigInt q;
        bi_divmod(&q, NULL, &lcm_d, &pc[k].den);
        bi_mul(&coeff[k], &pc[k].num, &q);
        if (!bi_is_zero(&coeff[k])) {
            deg = k;
        }
    }
    return t2_orbital_certify_poly(deg, coeff, t0, t1);
}

/* ========================================================================= */
/* Tier-2 Oracle 2: Faddeev-LeVerrier + Sturm-Habicht Inertia (n <= 5)       */
/* ========================================================================= */

int t2_sym_inertia_sturm(int n, const Rat *A, int stride, Inertia *out) {
    if (n <= 0 || n > 5 || stride < n) {
        return 0;
    }
    /* Faddeev-LeVerrier: B_1 = A, c_1 = -tr(B_1); B_k = A*(B_{k-1} + c_{k-1} I), c_k = -tr(B_k)/k */
    static Rat B[5][5];
    static Rat M[5][5];
    Rat char_c[6]; /* charpoly = x^n + char_c[1] x^(n-1) + ... + char_c[n] */
    rat_from_i64(&char_c[0], 1);

    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            B[i][j] = A[i * stride + j];
        }
    }
    for (int k = 1; k <= n; ++k) {
        if (k > 1) {
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    M[i][j] = B[i][j];
                    if (i == j) {
                        rat_add(&M[i][j], &M[i][j], &char_c[k - 1]);
                    }
                }
            }
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    Rat acc;
                    rat_zero(&acc);
                    for (int r = 0; r < n; ++r) {
                        Rat prod;
                        rat_mul(&prod, &A[i * stride + r], &M[r][j]);
                        rat_add(&acc, &acc, &prod);
                    }
                    B[i][j] = acc;
                }
            }
        }
        Rat tr;
        rat_zero(&tr);
        for (int i = 0; i < n; ++i) {
            rat_add(&tr, &tr, &B[i][i]);
        }
        Rat rk;
        rat_from_i64(&rk, -k);
        rat_div(&char_c[k], &tr, &rk);
    }

    /* Clear common denominator of charpoly */
    BigInt lcm_d;
    bi_from_i64(&lcm_d, 1);
    for (int k = 0; k <= n; ++k) {
        BigInt g, q;
        bi_gcd(&g, &lcm_d, &char_c[k].den);
        bi_divmod(&q, NULL, &char_c[k].den, &g);
        bi_mul(&lcm_d, &lcm_d, &q);
    }
    PolyZ pz;
    pz.deg = n;
    for (int k = 0; k <= n; ++k) {
        BigInt q;
        bi_divmod(&q, NULL, &lcm_d, &char_c[k].den);
        bi_mul(&pz.c[n - k], &char_c[k].num, &q);
    }
    poly_prim_pos(&pz);

    /* Multiplicity at 0 */
    int n_zero = 0;
    while (n_zero < pz.deg && bi_is_zero(&pz.c[n_zero])) {
        n_zero++;
    }
    PolyZ pnz;
    pnz.deg = pz.deg - n_zero;
    for (int i = 0; i <= pnz.deg; ++i) {
        pnz.c[i] = pz.c[i + n_zero];
    }

    /* Multiplicity-aware square-free decomposition for exact inertia */
    int n_pos = 0, n_neg = 0;
    PolyZ rem_p = pnz;
    while (rem_p.deg > 0) {
        PolyZ dp, g, sf;
        poly_deriv(&dp, &rem_p);
        poly_gcd_prim(&g, &rem_p, &dp);
        if (g.deg > 0) {
            poly_exact_div_prim(&sf, &rem_p, &g);
        } else {
            sf = rem_p;
        }
        n_pos += sturm_sqfree_halfline(&sf, 1);
        n_neg += sturm_sqfree_halfline(&sf, 0);
        if (g.deg <= 0) {
            break;
        }
        rem_p = g;
    }
    if (n_pos + n_zero + n_neg != n) {
        return 0;
    }
    out->n_pos = n_pos;
    out->n_zero = n_zero;
    out->n_neg = n_neg;
    return 1;
}

/* ========================================================================= */
/* Tier-2 Oracle 4: 2-Bus Rectangular AC-PF Nose Certification               */
/* ========================================================================= */

int t2_acpf_2bus_certify(const Rat *v_sq, const Rat *p_load, const Rat *q_load,
                         const Rat *g_line, const Rat *b_line) {
    /* Y2 = g^2 + b^2 > 0 */
    Rat g2, b2, y2;
    rat_mul(&g2, g_line, g_line);
    rat_mul(&b2, b_line, b_line);
    rat_add(&y2, &g2, &b2);
    if (y2.num.sign <= 0 || v_sq->num.sign <= 0) {
        return VERDICT_UNSAFE_PAST_NOSE;
    }
    /* M = Y2 * V1^2 - 2*(G*P + B*Q) */
    Rat gp, bq, gpbq, two, two_gpbq, y2v2, mid;
    rat_mul(&gp, g_line, p_load);
    rat_mul(&bq, b_line, q_load);
    rat_add(&gpbq, &gp, &bq);
    rat_from_i64(&two, 2);
    rat_mul(&two_gpbq, &two, &gpbq);
    rat_mul(&y2v2, &y2, v_sq);
    rat_sub(&mid, &y2v2, &two_gpbq);

    /* D = M^2 - 4 * Y2 * (P^2 + Q^2) */
    Rat mid2, p2, q2, s2, four, four_y2, rhs, disc;
    rat_mul(&mid2, &mid, &mid);
    rat_mul(&p2, p_load, p_load);
    rat_mul(&q2, q_load, q_load);
    rat_add(&s2, &p2, &q2);
    rat_from_i64(&four, 4);
    rat_mul(&four_y2, &four, &y2);
    rat_mul(&rhs, &four_y2, &s2);
    rat_sub(&disc, &mid2, &rhs);

    if (mid.num.sign > 0 && disc.num.sign > 0) {
        return VERDICT_SAFE_PRE_NOSE;
    }
    if (disc.num.sign == 0 && mid.num.sign > 0) {
        return VERDICT_SINGULAR_BOUNDARY;
    }
    return VERDICT_UNSAFE_PAST_NOSE;
}

/* ========================================================================= */
/* Tier-2 Oracle 5: Sparse DC M-Matrix & Rank-1 Kron Corridor Certifier      */
/* ========================================================================= */

int t2_dc_mmatrix_certify(int n_bus, int n_edges, const SparseEdge *edges,
                          const int *parents) {
    if (n_bus < 2 || n_bus > T2_MAX_BUS || n_edges < n_bus - 1 || n_edges > T2_MAX_EDGES) {
        return 0;
    }
    for (int i = 0; i < n_edges; ++i) {
        if (edges[i].u < 0 || edges[i].u >= n_bus ||
            edges[i].v < 0 || edges[i].v >= n_bus ||
            edges[i].u == edges[i].v) {
            return 0;
        }
        if (edges[i].w.num.sign <= 0) {
            return 0;
        }
    }
    if (parents[0] != 0) {
        return 0;
    }
    /* Verify every non-slack node has a valid parent edge and reaches slack bus 0 */
    for (int v = 1; v < n_bus; ++v) {
        int p = parents[v];
        if (p < 0 || p >= n_bus || p == v) {
            return 0;
        }
        int found = 0;
        for (int e = 0; e < n_edges; ++e) {
            if ((edges[e].u == v && edges[e].v == p) ||
                (edges[e].u == p && edges[e].v == v)) {
                found = 1;
                break;
            }
        }
        if (!found) {
            return 0;
        }
        /* Walk to root with cycle guard */
        int cur = v;
        int steps = 0;
        while (cur != 0 && steps < n_bus) {
            cur = parents[cur];
            steps++;
        }
        if (cur != 0) {
            return 0;
        }
    }
    return VERDICT_SAFE_SPD;
}

int t2_kron_corridor_certify(int n_bus, int n_base_edges, const SparseEdge *base_edges,
                             const int *parents, int target_u, int target_v,
                             const Rat *w_edge, const Rat x_sol[T2_MAX_BUS]) {
    /* 1. Certify base graph H0 is strictly SPD via connected positive M-matrix tree */
    if (t2_dc_mmatrix_certify(n_bus, n_base_edges, base_edges, parents) != VERDICT_SAFE_SPD) {
        return 0;
    }
    if (target_u < 0 || target_u >= n_bus || target_v < 0 || target_v >= n_bus || target_u == target_v) {
        return 0;
    }
    /* 2. Verify exact H0 * x = b where b = e_u - e_v (x[0] == 0 for grounded slack bus) */
    if (x_sol[0].num.sign != 0) {
        return 0;
    }
    static Rat res[T2_MAX_BUS];
    for (int i = 0; i < n_bus; ++i) {
        rat_zero(&res[i]);
    }
    for (int e = 0; e < n_base_edges; ++e) {
        int u = base_edges[e].u;
        int v = base_edges[e].v;
        Rat diff, flux;
        rat_sub(&diff, &x_sol[u], &x_sol[v]);
        rat_mul(&flux, &base_edges[e].w, &diff);
        if (u > 0) rat_add(&res[u], &res[u], &flux);
        if (v > 0) rat_sub(&res[v], &res[v], &flux);
    }
    for (int i = 1; i < n_bus; ++i) {
        Rat expected;
        if (i == target_u) rat_from_i64(&expected, 1);
        else if (i == target_v) rat_from_i64(&expected, -1);
        else rat_zero(&expected);
        if (rat_cmp(&res[i], &expected) != 0) {
            return 0;
        }
    }
    /* 3. Exact Rank-1 Kron determinant sign: 1 + w_edge * R_eff where R_eff = x[u] - x[v] > 0 */
    Rat r_eff, prod, one, kron;
    rat_sub(&r_eff, &x_sol[target_u], &x_sol[target_v]);
    if (r_eff.num.sign <= 0) {
        return 0;
    }
    rat_mul(&prod, w_edge, &r_eff);
    rat_from_i64(&one, 1);
    rat_add(&kron, &one, &prod);
    if (kron.num.sign > 0) {
        return VERDICT_SAFE_SPD;
    }
    if (kron.num.sign < 0) {
        return VERDICT_UNSAFE_UNSTABLE;
    }
    return VERDICT_SINGULAR_BOUNDARY;
}
