/*
 * Pure ISO C11 Zero-Float Verifier for the Silent Binary64 Cliff Atlas.
 *
 * Independent 0-shared-code verifier for `atlas_certificate.txt`:
 * - Zero floating-point types or arithmetic (no float/double/long double, no <math.h>)
 * - Zero dynamic allocation (no malloc/calloc/realloc/free)
 * - Zero compiler extensions (no __int128; strict -std=c11 -pedantic)
 * - Fixed-width 5120-bit signed multi-precision BigInt + exact reduced Rationals
 * - Built-in FIPS 180-4 SHA-256 certificate integrity check
 * - Independent verification of all 8 certificate kinds:
 *     DC_MMATRIX_SPANNING, SYM_INDEF_WITNESS, SYM_SPD_LDLT, SYM_KKT_INERTIA,
 *     LINEAR_SOLVE_SIGN, ACPF_KRAWCZYK, ACPF_PAST_NOSE, ORBITAL_CONJUNCTION
 *   including full P*A*P^T = L*D*L^T (1x1 and 2x2 Bunch-Kaufman blocks),
 *   full Faddeev-LeVerrier characteristic polynomial verification,
 *   multiplicity-aware primitive integer Sturm-Habicht root counting,
 *   exact rational interval Krawczyk contraction + determinant sign,
 *   and exact IEEE-754 binary64 representability verification.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ========================================================================= */
/* Fail-closed error reporting                                               */
/* ========================================================================= */

static void fail_msg(const char *msg) {
    fprintf(stderr, "VERIFY_FAIL: %s\n", msg);
    exit(1);
}

static void fail_case(const char *cid, const char *msg) {
    fprintf(stderr, "VERIFY_FAIL [%s]: %s\n", cid, msg);
    exit(1);
}

/* ========================================================================= */
/* FIPS 180-4 SHA-256 (self-contained, zero allocation)                      */
/* ========================================================================= */

typedef struct {
    uint32_t h[8];
    uint64_t total_len;
    uint8_t buf[64];
    size_t buf_len;
} Sha256Ctx;

static const uint32_t SHA256_K[64] = {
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

static uint32_t rotr32(uint32_t x, unsigned int n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_compress(Sha256Ctx *ctx, const uint8_t blk[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)blk[4 * i] << 24) |
               ((uint32_t)blk[4 * i + 1] << 16) |
               ((uint32_t)blk[4 * i + 2] << 8) |
               ((uint32_t)blk[4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7u) ^ rotr32(w[i - 15], 18u) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17u) ^ rotr32(w[i - 2], 19u) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

static void sha256_hex(const uint8_t *data, size_t len, char out_hex[65]) {
    Sha256Ctx ctx;
    ctx.h[0] = 0x6a09e667u; ctx.h[1] = 0xbb67ae85u;
    ctx.h[2] = 0x3c6ef372u; ctx.h[3] = 0xa54ff53au;
    ctx.h[4] = 0x510e527fu; ctx.h[5] = 0x9b05688cu;
    ctx.h[6] = 0x1f83d9abu; ctx.h[7] = 0x5be0cd19u;
    ctx.total_len = (uint64_t)len;
    ctx.buf_len = 0;

    size_t pos = 0;
    while (len - pos >= 64) {
        sha256_compress(&ctx, data + pos);
        pos += 64;
    }
    size_t rem = len - pos;
    if (rem > 0) {
        memcpy(ctx.buf, data + pos, rem);
    }
    ctx.buf[rem++] = 0x80u;
    if (rem > 56) {
        memset(ctx.buf + rem, 0, 64 - rem);
        sha256_compress(&ctx, ctx.buf);
        rem = 0;
    }
    memset(ctx.buf + rem, 0, 56 - rem);
    uint64_t bits = ctx.total_len * 8u;
    for (int i = 0; i < 8; ++i) {
        ctx.buf[56 + i] = (uint8_t)((bits >> (56 - 8 * i)) & 0xffu);
    }
    sha256_compress(&ctx, ctx.buf);

    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        uint32_t v = ctx.h[i];
        out_hex[8 * i + 0] = HEX[(v >> 28) & 0xfu];
        out_hex[8 * i + 1] = HEX[(v >> 24) & 0xfu];
        out_hex[8 * i + 2] = HEX[(v >> 20) & 0xfu];
        out_hex[8 * i + 3] = HEX[(v >> 16) & 0xfu];
        out_hex[8 * i + 4] = HEX[(v >> 12) & 0xfu];
        out_hex[8 * i + 5] = HEX[(v >> 8) & 0xfu];
        out_hex[8 * i + 6] = HEX[(v >> 4) & 0xfu];
        out_hex[8 * i + 7] = HEX[v & 0xfu];
    }
    out_hex[64] = '\0';
}

/* ========================================================================= */
/* Fixed-Width 5120-bit Signed Multi-Precision Integer (BI_LIMBS = 160)      */
/* ========================================================================= */

#define BI_LIMBS 160

typedef struct {
    int sign; /* -1, 0, or +1 */
    int len;  /* number of active limbs (0 iff sign == 0) */
    uint32_t d[BI_LIMBS];
} BigInt;

static void bi_zero(BigInt *a) {
    a->sign = 0;
    a->len = 0;
}

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0u) {
        a->len--;
    }
    if (a->len == 0) {
        a->sign = 0;
    }
}

static void bi_from_i64(BigInt *a, int64_t v) {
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
    if (mag > 0xffffffffu) {
        a->d[1] = (uint32_t)(mag >> 32);
        a->len = 2;
    } else {
        a->len = 1;
    }
}

static void bi_copy(BigInt *dst, const BigInt *src) {
    dst->sign = src->sign;
    dst->len = src->len;
    if (src->len > 0) {
        memcpy(dst->d, src->d, (size_t)src->len * sizeof(uint32_t));
    }
}

static void bi_neg_inplace(BigInt *a) {
    if (a->sign != 0) {
        a->sign = -a->sign;
    }
}

static int bi_is_zero(const BigInt *a) {
    return a->sign == 0;
}

static int bi_is_one(const BigInt *a) {
    return a->sign == 1 && a->len == 1 && a->d[0] == 1u;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) {
        return a->len < b->len ? -1 : 1;
    }
    for (int i = a->len - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) {
            return a->d[i] < b->d[i] ? -1 : 1;
        }
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) {
        return a->sign < b->sign ? -1 : 1;
    }
    if (a->sign == 0) {
        return 0;
    }
    int c = bi_cmp_abs(a, b);
    return a->sign > 0 ? c : -c;
}

static int bi_bitlen(const BigInt *a) {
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
    if (i == a->len) {
        return 0;
    }
    uint32_t w = a->d[i];
    int b = 0;
    while ((w & 1u) == 0u) {
        w >>= 1;
        b++;
    }
    return i * 32 + b;
}

static int bi_is_pow2_pos(const BigInt *a) {
    if (a->sign <= 0) {
        return 0;
    }
    return bi_bitlen(a) == bi_ctz(a) + 1;
}

static void bi_shr_bits(BigInt *a, int shift) {
    if (a->len == 0 || shift <= 0) {
        return;
    }
    int word_shift = shift / 32;
    int bit_shift = shift % 32;
    if (word_shift >= a->len) {
        bi_zero(a);
        return;
    }
    int new_len = a->len - word_shift;
    if (bit_shift == 0) {
        for (int i = 0; i < new_len; ++i) {
            a->d[i] = a->d[i + word_shift];
        }
    } else {
        for (int i = 0; i < new_len; ++i) {
            uint32_t lo = a->d[i + word_shift] >> bit_shift;
            uint32_t hi = (i + word_shift + 1 < a->len)
                              ? (a->d[i + word_shift + 1] << (32 - bit_shift))
                              : 0u;
            a->d[i] = lo | hi;
        }
    }
    a->len = new_len;
    bi_norm(a);
}

static void bi_shl_bits(BigInt *a, int shift) {
    if (a->len == 0 || shift <= 0) {
        return;
    }
    int word_shift = shift / 32;
    int bit_shift = shift % 32;
    int new_bits = bi_bitlen(a) + shift;
    if (new_bits > BI_LIMBS * 32) {
        fail_msg("BigInt overflow in shl");
    }
    int new_len = (new_bits + 31) / 32;
    for (int i = new_len - 1; i >= 0; --i) {
        uint32_t val = 0u;
        int src = i - word_shift;
        if (src >= 0 && src < a->len) {
            val |= a->d[src] << bit_shift;
        }
        if (bit_shift > 0 && src - 1 >= 0 && src - 1 < a->len) {
            val |= a->d[src - 1] >> (32 - bit_shift);
        }
        a->d[i] = val;
    }
    a->len = new_len;
    bi_norm(a);
}

static void bi_set_bit(BigInt *a, int bit_idx) {
    int w = bit_idx / 32;
    int b = bit_idx % 32;
    if (w >= BI_LIMBS) {
        fail_msg("BigInt overflow in set_bit");
    }
    while (a->len <= w) {
        a->d[a->len++] = 0u;
    }
    a->d[w] |= ((uint32_t)1u << b);
    if (a->sign == 0) {
        a->sign = 1;
    }
}

static void bi_add_mag(BigInt *out, const BigInt *a, const BigInt *b) {
    int n = a->len > b->len ? a->len : b->len;
    uint64_t carry = 0u;
    for (int i = 0; i < n; ++i) {
        uint64_t av = i < a->len ? (uint64_t)a->d[i] : 0u;
        uint64_t bv = i < b->len ? (uint64_t)b->d[i] : 0u;
        uint64_t s = av + bv + carry;
        out->d[i] = (uint32_t)(s & 0xffffffffu);
        carry = s >> 32;
    }
    if (carry != 0u) {
        if (n >= BI_LIMBS) {
            fail_msg("BigInt overflow in add");
        }
        out->d[n++] = (uint32_t)carry;
    }
    out->len = n;
    bi_norm(out);
}

/* Assumes |a| >= |b| */
static void bi_sub_mag(BigInt *out, const BigInt *a, const BigInt *b) {
    int64_t borrow = 0;
    for (int i = 0; i < a->len; ++i) {
        int64_t av = (int64_t)a->d[i];
        int64_t bv = i < b->len ? (int64_t)b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += ((int64_t)1 << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        out->d[i] = (uint32_t)diff;
    }
    out->len = a->len;
    bi_norm(out);
}

static void bi_add(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) {
        bi_copy(out, b);
        return;
    }
    if (b->sign == 0) {
        bi_copy(out, a);
        return;
    }
    BigInt tmp;
    if (a->sign == b->sign) {
        bi_add_mag(&tmp, a, b);
        tmp.sign = a->sign;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_zero(&tmp);
        } else if (c > 0) {
            bi_sub_mag(&tmp, a, b);
            tmp.sign = a->sign;
        } else {
            bi_sub_mag(&tmp, b, a);
            tmp.sign = b->sign;
        }
    }
    bi_copy(out, &tmp);
}

static void bi_sub(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt nb;
    bi_copy(&nb, b);
    bi_neg_inplace(&nb);
    bi_add(out, a, &nb);
}

static void bi_mul(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_zero(out);
        return;
    }
    int bits = bi_bitlen(a) + bi_bitlen(b);
    if (bits > BI_LIMBS * 32) {
        fail_msg("BigInt overflow in mul");
    }
    int max_len = a->len + b->len;
    if (max_len > BI_LIMBS) {
        max_len = BI_LIMBS;
    }
    BigInt res;
    res.sign = a->sign * b->sign;
    res.len = max_len;
    memset(res.d, 0, (size_t)max_len * sizeof(uint32_t));
    for (int i = 0; i < a->len; ++i) {
        uint64_t ai = (uint64_t)a->d[i];
        uint64_t carry = 0u;
        for (int j = 0; j < b->len; ++j) {
            int k = i + j;
            if (k >= BI_LIMBS) {
                if (ai != 0u && b->d[j] != 0u) {
                    fail_msg("BigInt limb overflow in mul");
                }
                continue;
            }
            uint64_t prod = ai * (uint64_t)b->d[j] + (uint64_t)res.d[k] + carry;
            res.d[k] = (uint32_t)(prod & 0xffffffffu);
            carry = prod >> 32;
        }
        int k = i + b->len;
        while (carry != 0u) {
            if (k >= BI_LIMBS) {
                fail_msg("BigInt carry overflow in mul");
            }
            uint64_t s = (uint64_t)res.d[k] + carry;
            res.d[k] = (uint32_t)(s & 0xffffffffu);
            carry = s >> 32;
            k++;
            if (k > res.len) {
                res.len = k;
            }
        }
    }
    bi_norm(&res);
    bi_copy(out, &res);
}

static void bi_mul_u32(BigInt *a, uint32_t m) {
    if (a->sign == 0 || m == 0u) {
        bi_zero(a);
        return;
    }
    uint64_t carry = 0u;
    for (int i = 0; i < a->len; ++i) {
        uint64_t p = (uint64_t)a->d[i] * (uint64_t)m + carry;
        a->d[i] = (uint32_t)(p & 0xffffffffu);
        carry = p >> 32;
    }
    if (carry != 0u) {
        if (a->len >= BI_LIMBS) {
            fail_msg("BigInt overflow in mul_u32");
        }
        a->d[a->len++] = (uint32_t)carry;
    }
}

static void bi_add_u32(BigInt *a, uint32_t v) {
    if (v == 0u) {
        return;
    }
    if (a->sign == 0) {
        a->sign = 1;
        a->len = 1;
        a->d[0] = v;
        return;
    }
    uint64_t carry = (uint64_t)v;
    for (int i = 0; i < a->len && carry != 0u; ++i) {
        uint64_t s = (uint64_t)a->d[i] + carry;
        a->d[i] = (uint32_t)(s & 0xffffffffu);
        carry = s >> 32;
    }
    if (carry != 0u) {
        if (a->len >= BI_LIMBS) {
            fail_msg("BigInt overflow in add_u32");
        }
        a->d[a->len++] = (uint32_t)carry;
    }
}

/* Unsigned magnitude division: |a| = q * |b| + r, with 0 <= r < |b|. */
static void bi_divmod_abs(BigInt *q_out, BigInt *r_out, const BigInt *a, const BigInt *b) {
    if (b->sign == 0) {
        fail_msg("Division by zero in BigInt");
    }
    BigInt rem, q;
    bi_copy(&rem, a);
    if (rem.sign < 0) rem.sign = 1;
    bi_zero(&q);

    BigInt div;
    bi_copy(&div, b);
    if (div.sign < 0) div.sign = 1;

    int b_bits = bi_bitlen(&div);
    while (rem.sign != 0 && bi_cmp_abs(&rem, &div) >= 0) {
        int r_bits = bi_bitlen(&rem);
        int shift = r_bits - b_bits;
        BigInt shifted;
        bi_copy(&shifted, &div);
        if (shift > 0) {
            bi_shl_bits(&shifted, shift);
        }
        if (bi_cmp_abs(&rem, &shifted) < 0) {
            shift--;
            bi_shr_bits(&shifted, 1);
        }
        bi_sub_mag(&rem, &rem, &shifted);
        if (rem.len > 0) rem.sign = 1;
        bi_set_bit(&q, shift);
    }
    if (q_out != NULL) {
        bi_copy(q_out, &q);
    }
    if (r_out != NULL) {
        bi_copy(r_out, &rem);
    }
}

/* Exact division: requires b | a. */
static void bi_div_exact(BigInt *out, const BigInt *a, const BigInt *b) {
    if (b->sign == 0) {
        fail_msg("Exact division by zero");
    }
    if (a->sign == 0) {
        bi_zero(out);
        return;
    }
    BigInt q, r;
    bi_divmod_abs(&q, &r, a, b);
    if (!bi_is_zero(&r)) {
        fail_msg("Non-zero remainder in bi_div_exact");
    }
    if (!bi_is_zero(&q)) {
        q.sign = a->sign * b->sign;
    }
    bi_copy(out, &q);
}

/* Stein's binary GCD on magnitudes; always returns >= 0. */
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
    BigInt u = {0, 0, {0}};
    BigInt v = {0, 0, {0}};
    bi_copy(&u, a); u.sign = 1;
    bi_copy(&v, b); v.sign = 1;

    int ku = bi_ctz(&u);
    int kv = bi_ctz(&v);
    int k = ku < kv ? ku : kv;
    bi_shr_bits(&u, ku);
    bi_shr_bits(&v, kv);

    while (v.sign != 0) {
        bi_shr_bits(&v, bi_ctz(&v));
        if (bi_cmp_abs(&u, &v) > 0) {
            BigInt tmp;
            bi_copy(&tmp, &u);
            bi_copy(&u, &v);
            bi_copy(&v, &tmp);
        }
        bi_sub_mag(&v, &v, &u);
        if (v.len > 0) v.sign = 1;
    }
    bi_shl_bits(&u, k);
    u.sign = u.len > 0 ? 1 : 0;
    bi_copy(out, &u);
}

static void bi_parse(BigInt *out, const char *s, size_t n) {
    if (n == 0) {
        fail_msg("Empty integer token");
    }
    size_t i = 0;
    int sign = 1;
    if (s[0] == '-') {
        sign = -1;
        i = 1;
    } else if (s[0] == '+') {
        fail_msg("Leading plus disallowed in canonical token");
    }
    if (i >= n) {
        fail_msg("Bare minus sign");
    }
    bi_zero(out);
    for (; i < n; ++i) {
        char c = s[i];
        if (c < '0' || c > '9') {
            fail_msg("Non-digit in integer token");
        }
        bi_mul_u32(out, 10u);
        bi_add_u32(out, (uint32_t)(c - '0'));
    }
    if (!bi_is_zero(out)) {
        out->sign = sign;
    }
}

static int bi_to_i64(const BigInt *a, int64_t *out) {
    if (a->sign == 0) {
        *out = 0;
        return 1;
    }
    if (a->len > 2) {
        return 0;
    }
    uint64_t mag = (uint64_t)a->d[0];
    if (a->len == 2) {
        mag |= ((uint64_t)a->d[1] << 32);
    }
    if (a->sign > 0) {
        if (mag > 0x7fffffffffffffffULL) return 0;
        *out = (int64_t)mag;
        return 1;
    } else {
        if (mag > 0x8000000000000000ULL) return 0;
        if (mag == 0x8000000000000000ULL) {
            *out = INT64_MIN;
        } else {
            *out = -(int64_t)mag;
        }
        return 1;
    }
}

/* ========================================================================= */
/* Exact Reduced Rational Numbers                                            */
/* ========================================================================= */

typedef struct {
    BigInt num;
    BigInt den; /* always > 0, gcd(|num|, den) == 1 */
} Rat;

static void rat_zero(Rat *r) {
    bi_zero(&r->num);
    bi_from_i64(&r->den, 1);
}

static void rat_from_i64(Rat *r, int64_t v) {
    bi_from_i64(&r->num, v);
    bi_from_i64(&r->den, 1);
}

static void rat_reduce(Rat *r) {
    if (bi_is_zero(&r->den)) {
        fail_msg("Zero denominator in Rat");
    }
    if (r->den.sign < 0) {
        bi_neg_inplace(&r->num);
        bi_neg_inplace(&r->den);
    }
    if (bi_is_zero(&r->num)) {
        bi_from_i64(&r->den, 1);
        return;
    }
    if (bi_is_one(&r->den)) {
        return;
    }
    BigInt g;
    bi_gcd(&g, &r->num, &r->den);
    if (!bi_is_one(&g)) {
        bi_div_exact(&r->num, &r->num, &g);
        bi_div_exact(&r->den, &r->den, &g);
    }
}

static void rat_from_bi_pair(Rat *r, const BigInt *n, const BigInt *d) {
    bi_copy(&r->num, n);
    bi_copy(&r->den, d);
    rat_reduce(r);
}

static void rat_copy(Rat *dst, const Rat *src) {
    bi_copy(&dst->num, &src->num);
    bi_copy(&dst->den, &src->den);
}

static void rat_neg(Rat *out, const Rat *a) {
    rat_copy(out, a);
    bi_neg_inplace(&out->num);
}

static void rat_abs(Rat *out, const Rat *a) {
    rat_copy(out, a);
    if (out->num.sign < 0) out->num.sign = 1;
}

static int rat_cmp(const Rat *a, const Rat *b) {
    if (a->num.sign != b->num.sign) {
        return a->num.sign < b->num.sign ? -1 : 1;
    }
    if (a->num.sign == 0) {
        return 0;
    }
    BigInt lhs, rhs;
    bi_mul(&lhs, &a->num, &b->den);
    bi_mul(&rhs, &b->num, &a->den);
    return bi_cmp(&lhs, &rhs);
}

static int rat_eq(const Rat *a, const Rat *b) {
    return bi_cmp(&a->num, &b->num) == 0 && bi_cmp(&a->den, &b->den) == 0;
}

static void rat_add(Rat *out, const Rat *a, const Rat *b) {
    if (bi_is_zero(&a->num)) {
        rat_copy(out, b);
        return;
    }
    if (bi_is_zero(&b->num)) {
        rat_copy(out, a);
        return;
    }
    BigInt g;
    bi_gcd(&g, &a->den, &b->den);
    BigInt ad_g, bd_g, t1, t2, num, den;
    if (bi_is_one(&g)) {
        bi_mul(&t1, &a->num, &b->den);
        bi_mul(&t2, &b->num, &a->den);
        bi_add(&num, &t1, &t2);
        bi_mul(&den, &a->den, &b->den);
    } else {
        bi_div_exact(&ad_g, &a->den, &g);
        bi_div_exact(&bd_g, &b->den, &g);
        bi_mul(&t1, &a->num, &bd_g);
        bi_mul(&t2, &b->num, &ad_g);
        bi_add(&num, &t1, &t2);
        bi_mul(&den, &ad_g, &b->den);
    }
    bi_copy(&out->num, &num);
    bi_copy(&out->den, &den);
    rat_reduce(out);
}

static void rat_sub(Rat *out, const Rat *a, const Rat *b) {
    Rat nb;
    rat_neg(&nb, b);
    rat_add(out, a, &nb);
}

static void rat_mul(Rat *out, const Rat *a, const Rat *b) {
    if (bi_is_zero(&a->num) || bi_is_zero(&b->num)) {
        rat_zero(out);
        return;
    }
    BigInt g1, g2, an, ad, bn, bd;
    bi_gcd(&g1, &a->num, &b->den);
    bi_gcd(&g2, &b->num, &a->den);
    bi_div_exact(&an, &a->num, &g1);
    bi_div_exact(&bd, &b->den, &g1);
    bi_div_exact(&bn, &b->num, &g2);
    bi_div_exact(&ad, &a->den, &g2);
    bi_mul(&out->num, &an, &bn);
    bi_mul(&out->den, &ad, &bd);
    rat_reduce(out);
}

static void rat_div(Rat *out, const Rat *a, const Rat *b) {
    if (bi_is_zero(&b->num)) {
        fail_msg("Division by zero in Rat");
    }
    Rat inv;
    bi_copy(&inv.num, &b->den);
    bi_copy(&inv.den, &b->num);
    if (inv.den.sign < 0) {
        bi_neg_inplace(&inv.num);
        bi_neg_inplace(&inv.den);
    }
    rat_mul(out, a, &inv);
}

static void rat_parse(Rat *out, const char *tok) {
    const char *slash = strchr(tok, '/');
    if (slash == NULL) {
        bi_parse(&out->num, tok, strlen(tok));
        bi_from_i64(&out->den, 1);
    } else {
        if (strchr(slash + 1, '/') != NULL) {
            fail_msg("Multiple slashes in rational token");
        }
        bi_parse(&out->num, tok, (size_t)(slash - tok));
        bi_parse(&out->den, slash + 1, strlen(slash + 1));
        if (out->den.sign <= 0) {
            fail_msg("Non-positive denominator in rational token");
        }
        rat_reduce(out);
    }
}

/* Exact IEEE-754 binary64 representability check (zero floating-point ops). */
static int rat_is_exact_binary64(const Rat *q) {
    if (bi_is_zero(&q->num)) {
        return 1;
    }
    if (!bi_is_pow2_pos(&q->den)) {
        return 0;
    }
    int den_shift = bi_ctz(&q->den);
    BigInt m;
    bi_copy(&m, &q->num);
    m.sign = 1;
    int num_tz = bi_ctz(&m);
    bi_shr_bits(&m, num_tz);
    int e = num_tz - den_shift;
    int m_bits = bi_bitlen(&m);
    int e_unb = e + m_bits - 1;
    if (e_unb >= -1022 && e_unb <= 1023) {
        return m_bits <= 53;
    }
    if (e_unb >= -1074 && e_unb <= -1023) {
        return e >= -1074;
    }
    return 0;
}

/* ========================================================================= */
/* Exact Integer Polynomials & Sturm-Habicht Root Counting                   */
/* ========================================================================= */

#define MAX_POLY_DEG 12

typedef struct {
    int deg; /* -1 for zero polynomial */
    BigInt c[MAX_POLY_DEG + 1];
} PolyZ;

static void pz_zero(PolyZ *p) {
    p->deg = -1;
}

static void pz_trim(PolyZ *p) {
    while (p->deg >= 0 && bi_is_zero(&p->c[p->deg])) {
        p->deg--;
    }
}

static void pz_copy(PolyZ *dst, const PolyZ *src) {
    dst->deg = src->deg;
    for (int i = 0; i <= src->deg; ++i) {
        bi_copy(&dst->c[i], &src->c[i]);
    }
}

static void pz_primitive(PolyZ *p, int keep_sign) {
    pz_trim(p);
    if (p->deg < 0) return;
    BigInt g;
    bi_zero(&g);
    for (int i = 0; i <= p->deg; ++i) {
        if (!bi_is_zero(&p->c[i])) {
            bi_gcd(&g, &g, &p->c[i]);
        }
    }
    if (!bi_is_zero(&g) && !bi_is_one(&g)) {
        for (int i = 0; i <= p->deg; ++i) {
            bi_div_exact(&p->c[i], &p->c[i], &g);
        }
    }
    if (!keep_sign && p->c[p->deg].sign < 0) {
        for (int i = 0; i <= p->deg; ++i) {
            bi_neg_inplace(&p->c[i]);
        }
    }
}

static void pz_deriv(PolyZ *out, const PolyZ *p) {
    if (p->deg <= 0) {
        pz_zero(out);
        return;
    }
    out->deg = p->deg - 1;
    for (int i = 1; i <= p->deg; ++i) {
        BigInt k;
        bi_from_i64(&k, (int64_t)i);
        bi_mul(&out->c[i - 1], &p->c[i], &k);
    }
    pz_trim(out);
}

static void pz_pseudo_rem(PolyZ *out, const PolyZ *a, const PolyZ *b) {
    PolyZ r;
    pz_copy(&r, a);
    pz_trim(&r);
    if (b->deg < 0) {
        fail_msg("Pseudo-remainder by zero polynomial");
    }
    if (r.deg < b->deg) {
        pz_copy(out, &r);
        return;
    }
    BigInt lc_b;
    bi_copy(&lc_b, &b->c[b->deg]);
    BigInt lc_b_abs;
    bi_copy(&lc_b_abs, &lc_b);
    if (lc_b_abs.sign < 0) lc_b_abs.sign = 1;

    while (r.deg >= b->deg) {
        int shift = r.deg - b->deg;
        BigInt lc_r;
        bi_copy(&lc_r, &r.c[r.deg]);
        for (int i = 0; i <= r.deg; ++i) {
            bi_mul(&r.c[i], &r.c[i], &lc_b_abs);
        }
        if (lc_b.sign < 0) {
            bi_neg_inplace(&lc_r);
        }
        for (int i = 0; i <= b->deg; ++i) {
            BigInt prod;
            bi_mul(&prod, &lc_r, &b->c[i]);
            bi_sub(&r.c[i + shift], &r.c[i + shift], &prod);
        }
        pz_trim(&r);
    }
    pz_copy(out, &r);
}

/* Exact division of integer polynomials: requires b | a in Q[x] with integer result after scaling?
 * Wait: in primitive GCD and square-free decomposition, b is primitive so by Gauss's Lemma b | a in Z[x]! */
static void pz_exact_div(PolyZ *out, const PolyZ *a, const PolyZ *b) {
    if (b->deg < 0) {
        fail_msg("Poly exact div by zero");
    }
    if (a->deg < b->deg) {
        if (a->deg < 0) {
            pz_zero(out);
            return;
        }
        fail_msg("Poly exact div degree underflow");
    }
    PolyZ rem;
    pz_copy(&rem, a);
    int qdeg = a->deg - b->deg;
    out->deg = qdeg;
    for (int i = 0; i <= qdeg; ++i) {
        bi_zero(&out->c[i]);
    }
    for (int k = qdeg; k >= 0; --k) {
        int idx = k + b->deg;
        if (idx > rem.deg || bi_is_zero(&rem.c[idx])) {
            continue;
        }
        BigInt qk;
        bi_div_exact(&qk, &rem.c[idx], &b->c[b->deg]);
        bi_copy(&out->c[k], &qk);
        for (int i = 0; i <= b->deg; ++i) {
            BigInt prod;
            bi_mul(&prod, &qk, &b->c[i]);
            bi_sub(&rem.c[k + i], &rem.c[k + i], &prod);
        }
        pz_trim(&rem);
    }
    if (rem.deg >= 0) {
        fail_msg("Non-zero remainder in pz_exact_div");
    }
    pz_trim(out);
}

static void pz_gcd(PolyZ *out, const PolyZ *a, const PolyZ *b) {
    PolyZ u, v;
    pz_copy(&u, a); pz_primitive(&u, 0);
    pz_copy(&v, b); pz_primitive(&v, 0);
    while (v.deg >= 0) {
        if (v.deg == 0) {
            out->deg = 0;
            bi_from_i64(&out->c[0], 1);
            return;
        }
        PolyZ r;
        pz_pseudo_rem(&r, &u, &v);
        pz_primitive(&r, 0);
        pz_copy(&u, &v);
        pz_copy(&v, &r);
    }
    pz_primitive(&u, 0);
    pz_copy(out, &u);
}

/* Sign of p(x) for exact rational x = num/den (den > 0). */
static int pz_eval_sign_rat(const PolyZ *p, const Rat *x) {
    if (p->deg < 0) return 0;
    if (p->deg == 0) return p->c[0].sign;
    BigInt acc, qpow, term;
    bi_copy(&acc, &p->c[p->deg]);
    bi_from_i64(&qpow, 1);
    for (int i = p->deg - 1; i >= 0; --i) {
        bi_mul(&acc, &acc, &x->num);
        bi_mul(&qpow, &qpow, &x->den);
        bi_mul(&term, &p->c[i], &qpow);
        bi_add(&acc, &acc, &term);
    }
    return acc.sign;
}

static int sign_variations(const int *signs, int n) {
    int prev = 0;
    int v = 0;
    for (int i = 0; i < n; ++i) {
        if (signs[i] == 0) continue;
        if (prev != 0 && signs[i] != prev) {
            v++;
        }
        prev = signs[i];
    }
    return v;
}

/* Sturm chain for a square-free polynomial f (deg >= 1, primitive). */
static int sturm_count_open_sqf(const PolyZ *f, int use_inf_a, const Rat *a, int use_inf_b, const Rat *b) {
    if (f->deg <= 0) return 0;
    PolyZ chain[MAX_POLY_DEG + 2];
    int clen = 0;
    pz_copy(&chain[clen], f);
    pz_primitive(&chain[clen], 1);
    clen++;
    pz_deriv(&chain[clen], &chain[0]);
    pz_primitive(&chain[clen], 1);
    clen++;

    while (chain[clen - 1].deg > 0) {
        PolyZ rem;
        pz_pseudo_rem(&rem, &chain[clen - 2], &chain[clen - 1]);
        if (rem.deg < 0) break;
        for (int i = 0; i <= rem.deg; ++i) {
            bi_neg_inplace(&rem.c[i]);
        }
        pz_primitive(&rem, 1);
        pz_copy(&chain[clen], &rem);
        clen++;
        if (clen > MAX_POLY_DEG + 1) {
            fail_msg("Sturm chain length overflow");
        }
    }

    int sa[MAX_POLY_DEG + 2];
    int sb[MAX_POLY_DEG + 2];
    for (int i = 0; i < clen; ++i) {
        if (use_inf_a < 0) {
            /* -infinity */
            int lc_s = chain[i].c[chain[i].deg].sign;
            sa[i] = (chain[i].deg % 2 == 0) ? lc_s : -lc_s;
        } else {
            sa[i] = pz_eval_sign_rat(&chain[i], a);
        }
        if (use_inf_b > 0) {
            /* +infinity */
            sb[i] = chain[i].c[chain[i].deg].sign;
        } else {
            sb[i] = pz_eval_sign_rat(&chain[i], b);
        }
    }

    int cnt = sign_variations(sa, clen) - sign_variations(sb, clen);
    /* Subtract exact right endpoint root if b is finite and f(b) == 0 */
    if (use_inf_b == 0 && pz_eval_sign_rat(&chain[0], b) == 0) {
        cnt -= 1;
    }
    if (cnt < 0) {
        fail_msg("Negative Sturm root count");
    }
    return cnt;
}

/* Yun's square-free decomposition + multiplicity-weighted Sturm root count on (a, b). */
static int sturm_roots_mult_open(const PolyZ *p, int use_inf_a, const Rat *a, int use_inf_b, const Rat *b) {
    PolyZ f;
    pz_copy(&f, p);
    pz_primitive(&f, 0);
    if (f.deg <= 0) return 0;

    PolyZ df, g, w, y, z, factor;
    pz_deriv(&df, &f);
    pz_gcd(&g, &f, &df);
    pz_exact_div(&w, &f, &g);

    int total = 0;
    int mult = 1;
    while (w.deg > 0) {
        pz_gcd(&y, &w, &g);
        pz_exact_div(&z, &w, &y);
        if (z.deg > 0) {
            pz_copy(&factor, &z);
            pz_primitive(&factor, 0);
            total += mult * sturm_count_open_sqf(&factor, use_inf_a, a, use_inf_b, b);
        }
        pz_copy(&w, &y);
        pz_exact_div(&g, &g, &y);
        mult++;
    }
    return total;
}

static void sturm_habicht_inertia(const PolyZ *charpoly, int *n_pos, int *n_zero, int *n_neg) {
    PolyZ p;
    pz_copy(&p, charpoly);
    pz_trim(&p);
    if (p.deg <= 0) {
        fail_msg("Invalid charpoly degree");
    }
    int z_mult = 0;
    while (z_mult <= p.deg && bi_is_zero(&p.c[z_mult])) {
        z_mult++;
    }
    PolyZ q;
    q.deg = p.deg - z_mult;
    for (int i = 0; i <= q.deg; ++i) {
        bi_copy(&q.c[i], &p.c[i + z_mult]);
    }
    Rat zero_r;
    rat_zero(&zero_r);
    int np = 0, nn = 0;
    if (q.deg > 0) {
        np = sturm_roots_mult_open(&q, 0, &zero_r, +1, NULL);
        nn = sturm_roots_mult_open(&q, -1, NULL, 0, &zero_r);
    }
    if (np + z_mult + nn != p.deg) {
        fail_msg("Sturm-Habicht inertia sum != matrix dimension (complex eigenvalues?)");
    }
    *n_pos = np;
    *n_zero = z_mult;
    *n_neg = nn;
}

/* ========================================================================= */
/* Static Workspace & Token/Line Parser                                      */
/* ========================================================================= */

#define MAX_CERT_BYTES (2 * 1024 * 1024)
#define MAX_LINES 24000
#define MAX_CASES 512
#define MAX_ID_LEN 96
#define MAX_SPARSE_N 128
#define MAX_NNZ 512
#define MAX_DENSE_N 16
#define MAX_DC_BUS 128
#define MAX_DC_EDGES 256
#define MAX_KW_DIM 6

static uint8_t g_raw_buf[MAX_CERT_BYTES + 1];
static char *g_lines[MAX_LINES];
static int g_num_lines = 0;

static char g_seen_ids[MAX_CASES][MAX_ID_LEN];
static int g_seen_count = 0;

typedef struct {
    char key[64];
    int count;
} KeyCount;

static KeyCount g_domain_counts[32];
static int g_num_domains = 0;
static KeyCount g_kind_counts[32];
static int g_num_kinds = 0;

typedef struct {
    int r;
    int c;
    Rat v;
} SparseEntry;

static SparseEntry g_sparse[MAX_NNZ];
static int g_sparse_n = 0;
static int g_sparse_nnz = 0;

static Rat g_mat[MAX_DENSE_N][MAX_DENSE_N];
static Rat g_L[MAX_DENSE_N][MAX_DENSE_N];
static Rat g_D[MAX_DENSE_N][MAX_DENSE_N];
static Rat g_LD[MAX_DENSE_N][MAX_DENSE_N];
static Rat g_LDLT[MAX_DENSE_N][MAX_DENSE_N];
static Rat g_PAPT[MAX_DENSE_N][MAX_DENSE_N];
static Rat g_fl_B[MAX_DENSE_N][MAX_DENSE_N];
static Rat g_fl_AB[MAX_DENSE_N][MAX_DENSE_N];

static int g_dc_parents[MAX_DC_BUS];
static int g_dc_u[MAX_DC_EDGES];
static int g_dc_v[MAX_DC_EDGES];
static Rat g_dc_w[MAX_DC_EDGES];

static BigInt g_witness[MAX_SPARSE_N];
static Rat g_rhs[MAX_DENSE_N];
static Rat g_sol[MAX_DENSE_N];

static void bump_count(KeyCount *arr, int *len, int cap, const char *key) {
    for (int i = 0; i < *len; ++i) {
        if (strcmp(arr[i].key, key) == 0) {
            arr[i].count++;
            return;
        }
    }
    if (*len >= cap || strlen(key) >= 64) {
        fail_msg("KeyCount table overflow");
    }
    strcpy(arr[*len].key, key);
    arr[*len].count = 1;
    (*len)++;
}

static void sort_counts(KeyCount *arr, int len) {
    for (int i = 0; i < len; ++i) {
        for (int j = i + 1; j < len; ++j) {
            if (strcmp(arr[j].key, arr[i].key) < 0) {
                KeyCount tmp = arr[i];
                arr[i] = arr[j];
                arr[j] = tmp;
            }
        }
    }
}

/* Split a line into whitespace-separated tokens (modifies a static line copy). */
#define MAX_TOKS 256
static char g_tok_buf[4096];
static char *g_toks[MAX_TOKS];

static int split_line(const char *line) {
    size_t len = strlen(line);
    if (len >= sizeof(g_tok_buf)) {
        fail_msg("Line exceeds token buffer size");
    }
    memcpy(g_tok_buf, line, len + 1);
    int nt = 0;
    char *p = g_tok_buf;
    while (*p != '\0') {
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '\0') break;
        if (nt >= MAX_TOKS) {
            fail_msg("Too many tokens on line");
        }
        g_toks[nt++] = p;
        while (*p != '\0' && *p != ' ' && *p != '\t') p++;
        if (*p != '\0') {
            *p++ = '\0';
        }
    }
    return nt;
}

static int parse_int_strict(const char *s) {
    BigInt bi;
    bi_parse(&bi, s, strlen(s));
    int64_t v = 0;
    if (!bi_to_i64(&bi, &v) || v < -1000000000LL || v > 1000000000LL) {
        fail_msg("Integer out of bounds");
    }
    return (int)v;
}

/* ========================================================================= */
/* Matrix Parsing (Dense & Sparse) + Exact Verification Helpers              */
/* ========================================================================= */

static int parse_matrix_stream(const char *cid, int *idx_io, const char *prefix,
                               int bin64_flag, int *is_dense_out, int *n_out) {
    int idx = *idx_io;
    if (idx >= g_num_lines) fail_case(cid, "Unexpected EOF in matrix header");
    int nt = split_line(g_lines[idx++]);
    char dense_tag[32], sparse_tag[32];
    snprintf(dense_tag, sizeof(dense_tag), "%s_DENSE", prefix);
    snprintf(sparse_tag, sizeof(sparse_tag), "%s_SPARSE", prefix);

    if (nt == 2 && strcmp(g_toks[0], dense_tag) == 0) {
        int n = parse_int_strict(g_toks[1]);
        if (n <= 0 || n > MAX_DENSE_N) fail_case(cid, "Dense matrix dimension out of bounds");
        for (int i = 0; i < n; ++i) {
            if (idx >= g_num_lines) fail_case(cid, "Unexpected EOF in dense matrix row");
            int rt = split_line(g_lines[idx++]);
            if (rt != n + 1 || strcmp(g_toks[0], "R") != 0) {
                fail_case(cid, "Malformed R row in dense matrix");
            }
            for (int j = 0; j < n; ++j) {
                rat_parse(&g_mat[i][j], g_toks[1 + j]);
                if (bin64_flag && !rat_is_exact_binary64(&g_mat[i][j])) {
                    fail_case(cid, "Dense matrix entry not exact binary64");
                }
            }
        }
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (!rat_eq(&g_mat[i][j], &g_mat[j][i])) {
                    fail_case(cid, "Dense matrix not symmetric");
                }
            }
        }
        *is_dense_out = 1;
        *n_out = n;
        *idx_io = idx;
        return 1;
    } else if (nt == 3 && strcmp(g_toks[0], sparse_tag) == 0) {
        int n = parse_int_strict(g_toks[1]);
        int nnz = parse_int_strict(g_toks[2]);
        if (n <= 0 || n > MAX_SPARSE_N || nnz < 0 || nnz > MAX_NNZ) {
            fail_case(cid, "Sparse matrix size out of bounds");
        }
        g_sparse_n = n;
        g_sparse_nnz = nnz;
        for (int k = 0; k < nnz; ++k) {
            if (idx >= g_num_lines) fail_case(cid, "Unexpected EOF in sparse entry");
            int et = split_line(g_lines[idx++]);
            if (et != 4 || strcmp(g_toks[0], "E") != 0) {
                fail_case(cid, "Malformed E sparse entry");
            }
            int r = parse_int_strict(g_toks[1]);
            int c = parse_int_strict(g_toks[2]);
            if (r < 0 || r >= n || c < r || c >= n) {
                fail_case(cid, "Invalid sparse entry coordinates (require 0 <= r <= c < n)");
            }
            g_sparse[k].r = r;
            g_sparse[k].c = c;
            rat_parse(&g_sparse[k].v, g_toks[3]);
            if (bin64_flag && !rat_is_exact_binary64(&g_sparse[k].v)) {
                fail_case(cid, "Sparse matrix entry not exact binary64");
            }
            /* Reject duplicate (r, c) pairs */
            for (int prev = 0; prev < k; ++prev) {
                if (g_sparse[prev].r == r && g_sparse[prev].c == c) {
                    fail_case(cid, "Duplicate sparse matrix entry");
                }
            }
        }
        /* Also populate g_mat if n <= MAX_DENSE_N so LDL^T/charpoly work uniformly */
        if (n <= MAX_DENSE_N) {
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    rat_zero(&g_mat[i][j]);
                }
            }
            for (int k = 0; k < nnz; ++k) {
                int r = g_sparse[k].r;
                int c = g_sparse[k].c;
                rat_copy(&g_mat[r][c], &g_sparse[k].v);
                rat_copy(&g_mat[c][r], &g_sparse[k].v);
            }
        }
        *is_dense_out = 0;
        *n_out = n;
        *idx_io = idx;
        return 1;
    } else {
        fail_case(cid, "Unknown matrix header");
        return 0;
    }
}

static void eval_quad_form(int is_dense, int n, const BigInt *v, Rat *out) {
    rat_zero(out);
    if (is_dense) {
        for (int i = 0; i < n; ++i) {
            if (bi_is_zero(&v[i])) continue;
            for (int j = 0; j < n; ++j) {
                if (bi_is_zero(&v[j]) || bi_is_zero(&g_mat[i][j].num)) continue;
                BigInt vivj;
                bi_mul(&vivj, &v[i], &v[j]);
                Rat rv, term;
                bi_copy(&rv.num, &vivj);
                bi_from_i64(&rv.den, 1);
                rat_mul(&term, &g_mat[i][j], &rv);
                rat_add(out, out, &term);
            }
        }
    } else {
        for (int k = 0; k < g_sparse_nnz; ++k) {
            int r = g_sparse[k].r;
            int c = g_sparse[k].c;
            if (bi_is_zero(&v[r]) || bi_is_zero(&v[c])) continue;
            BigInt vrvc;
            bi_mul(&vrvc, &v[r], &v[c]);
            if (r != c) {
                bi_mul_u32(&vrvc, 2u);
            }
            Rat rv, term;
            bi_copy(&rv.num, &vrvc);
            bi_from_i64(&rv.den, 1);
            rat_mul(&term, &g_sparse[k].v, &rv);
            rat_add(out, out, &term);
        }
    }
}

/* Parse and verify P*A*P^T = L*D*L^T for dense matrix in g_mat (size n <= MAX_DENSE_N). */
static void parse_and_verify_ldlt(const char *cid, int *idx_io, int n,
                                  int *n_pos_out, int *n_zero_out, int *n_neg_out,
                                  Rat *det_out) {
    if (n > MAX_DENSE_N) {
        fail_case(cid, "LDLT dimension exceeds MAX_DENSE_N");
    }
    int idx = *idx_io;
    if (idx >= g_num_lines) fail_case(cid, "EOF at LDLT_PERM");
    int pt = split_line(g_lines[idx++]);
    if (pt != n + 1 || strcmp(g_toks[0], "LDLT_PERM") != 0) {
        fail_case(cid, "Malformed LDLT_PERM");
    }
    int perm[MAX_DENSE_N];
    int used[MAX_DENSE_N];
    memset(used, 0, sizeof(used));
    for (int i = 0; i < n; ++i) {
        int p = parse_int_strict(g_toks[1 + i]);
        if (p < 0 || p >= n || used[p]) {
            fail_case(cid, "Invalid permutation in LDLT_PERM");
        }
        used[p] = 1;
        perm[i] = p;
    }

    if (idx >= g_num_lines) fail_case(cid, "EOF at LDLT_BLOCKS");
    int bt = split_line(g_lines[idx++]);
    if (bt != 2 || strcmp(g_toks[0], "LDLT_BLOCKS") != 0) {
        fail_case(cid, "Malformed LDLT_BLOCKS");
    }
    int nb = parse_int_strict(g_toks[1]);
    if (nb <= 0 || nb > n) fail_case(cid, "Invalid LDLT block count");

    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            rat_zero(&g_D[i][j]);
        }
    }

    int pos = 0;
    int n_pos = 0, n_zero = 0, n_neg = 0;
    Rat det;
    rat_from_i64(&det, 1);

    for (int b = 0; b < nb; ++b) {
        if (idx >= g_num_lines) fail_case(cid, "EOF in LDLT block");
        int kt = split_line(g_lines[idx++]);
        if (kt == 2 && strcmp(g_toks[0], "B1") == 0) {
            if (pos >= n) fail_case(cid, "LDLT blocks overflow dimension");
            Rat dval;
            rat_parse(&dval, g_toks[1]);
            rat_copy(&g_D[pos][pos], &dval);
            if (dval.num.sign > 0) n_pos++;
            else if (dval.num.sign < 0) n_neg++;
            else n_zero++;
            rat_mul(&det, &det, &dval);
            pos += 1;
        } else if (kt == 4 && strcmp(g_toks[0], "B2") == 0) {
            if (pos + 2 > n) fail_case(cid, "LDLT B2 block overflows dimension");
            Rat a, b_val, c;
            rat_parse(&a, g_toks[1]);
            rat_parse(&b_val, g_toks[2]);
            rat_parse(&c, g_toks[3]);
            rat_copy(&g_D[pos][pos], &a);
            rat_copy(&g_D[pos][pos + 1], &b_val);
            rat_copy(&g_D[pos + 1][pos], &b_val);
            rat_copy(&g_D[pos + 1][pos + 1], &c);
            Rat ac, b2, det2;
            rat_mul(&ac, &a, &c);
            rat_mul(&b2, &b_val, &b_val);
            rat_sub(&det2, &ac, &b2);
            if (det2.num.sign >= 0) {
                fail_case(cid, "2x2 Bunch-Kaufman block must have det < 0");
            }
            n_pos += 1;
            n_neg += 1;
            rat_mul(&det, &det, &det2);
            pos += 2;
        } else {
            fail_case(cid, "Unknown LDLT block tag");
        }
    }
    if (pos != n) {
        fail_case(cid, "LDLT block sizes do not sum to n");
    }

    for (int i = 0; i < n; ++i) {
        if (idx >= g_num_lines) fail_case(cid, "EOF in L matrix");
        int lt = split_line(g_lines[idx++]);
        if (lt != n + 1 || strcmp(g_toks[0], "L") != 0) {
            fail_case(cid, "Malformed L row");
        }
        for (int j = 0; j < n; ++j) {
            rat_parse(&g_L[i][j], g_toks[1 + j]);
        }
        Rat one;
        rat_from_i64(&one, 1);
        if (!rat_eq(&g_L[i][i], &one)) {
            fail_case(cid, "L diagonal entry != 1");
        }
        for (int j = i + 1; j < n; ++j) {
            if (!bi_is_zero(&g_L[i][j].num)) {
                fail_case(cid, "L not strictly lower triangular");
            }
        }
    }

    /* Compute LD = L * D, then LDLT = LD * L^T, and compare with P*A*P^T. */
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            rat_zero(&g_LD[i][j]);
            for (int k = 0; k < n; ++k) {
                if (bi_is_zero(&g_L[i][k].num) || bi_is_zero(&g_D[k][j].num)) continue;
                Rat prod;
                rat_mul(&prod, &g_L[i][k], &g_D[k][j]);
                rat_add(&g_LD[i][j], &g_LD[i][j], &prod);
            }
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            rat_zero(&g_LDLT[i][j]);
            for (int k = 0; k < n; ++k) {
                if (bi_is_zero(&g_LD[i][k].num) || bi_is_zero(&g_L[j][k].num)) continue;
                Rat prod;
                rat_mul(&prod, &g_LD[i][k], &g_L[j][k]);
                rat_add(&g_LDLT[i][j], &g_LDLT[i][j], &prod);
            }
            rat_copy(&g_PAPT[i][j], &g_mat[perm[i]][perm[j]]);
            if (!rat_eq(&g_LDLT[i][j], &g_PAPT[i][j])) {
                fail_case(cid, "P*A*P^T != L*D*L^T reconstruction mismatch");
            }
        }
    }

    *n_pos_out = n_pos;
    *n_zero_out = n_zero;
    *n_neg_out = n_neg;
    if (det_out != NULL) {
        rat_copy(det_out, &det);
    }
    *idx_io = idx;
}

/* Independent exact Faddeev-LeVerrier characteristic polynomial check (all n+1 coeffs!). */
static void verify_charpoly_and_sturm(const char *cid, int *idx_io, int n,
                                      int has_ldlt, int ld_p, int ld_z, int ld_m,
                                      const Rat *ld_det,
                                      int *st_p_out, int *st_z_out, int *st_m_out) {
    if (n > MAX_DENSE_N || n > MAX_POLY_DEG) {
        fail_case(cid, "Charpoly dimension exceeds limit");
    }
    int idx = *idx_io;
    if (idx >= g_num_lines) fail_case(cid, "EOF at CHARPOLY");
    int ct = split_line(g_lines[idx++]);
    if (ct < 4 || strcmp(g_toks[0], "CHARPOLY") != 0) {
        fail_case(cid, "Malformed CHARPOLY");
    }
    int deg = parse_int_strict(g_toks[1]);
    if (deg != n || ct != deg + 3) {
        fail_case(cid, "CHARPOLY degree/length mismatch");
    }
    PolyZ pz;
    pz.deg = deg;
    for (int k = 0; k <= deg; ++k) {
        bi_parse(&pz.c[k], g_toks[2 + k], strlen(g_toks[2 + k]));
    }
    if (pz.c[deg].sign <= 0) {
        fail_case(cid, "CHARPOLY leading coefficient must be positive");
    }

    /* Recompute monic characteristic polynomial coeffs fl[0..n] of det(xI - M) via Faddeev-LeVerrier */
    Rat fl[MAX_POLY_DEG + 1];
    rat_from_i64(&fl[n], 1);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            rat_from_i64(&g_fl_B[i][j], i == j ? 1 : 0);
        }
    }
    for (int k = 1; k <= n; ++k) {
        /* AB = M * B */
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                rat_zero(&g_fl_AB[i][j]);
                for (int t = 0; t < n; ++t) {
                    if (bi_is_zero(&g_mat[i][t].num) || bi_is_zero(&g_fl_B[t][j].num)) continue;
                    Rat prod;
                    rat_mul(&prod, &g_mat[i][t], &g_fl_B[t][j]);
                    rat_add(&g_fl_AB[i][j], &g_fl_AB[i][j], &prod);
                }
            }
        }
        Rat tr;
        rat_zero(&tr);
        for (int i = 0; i < n; ++i) {
            rat_add(&tr, &tr, &g_fl_AB[i][i]);
        }
        Rat ck, rk;
        rat_from_i64(&rk, -(int64_t)k);
        rat_div(&ck, &tr, &rk);
        rat_copy(&fl[n - k], &ck);
        /* B_next = AB + ck * I */
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                rat_copy(&g_fl_B[i][j], &g_fl_AB[i][j]);
                if (i == j) {
                    rat_add(&g_fl_B[i][j], &g_fl_B[i][j], &ck);
                }
            }
        }
    }
    /* Cayley-Hamilton check: B_n must be identically zero */
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (!bi_is_zero(&g_fl_B[i][j].num)) {
                fail_case(cid, "Faddeev-LeVerrier Cayley-Hamilton failure");
            }
        }
    }
    /* Verify every single coefficient pz[k] / pz[n] == fl[k] */
    for (int k = 0; k <= n; ++k) {
        Rat got;
        rat_from_bi_pair(&got, &pz.c[k], &pz.c[n]);
        if (!rat_eq(&got, &fl[k])) {
            fail_case(cid, "CHARPOLY coefficient mismatch vs Faddeev-LeVerrier");
        }
    }
    if (has_ldlt && ld_det != NULL) {
        Rat det_cp;
        BigInt num_det;
        bi_copy(&num_det, &pz.c[0]);
        if (n % 2 == 1) bi_neg_inplace(&num_det);
        rat_from_bi_pair(&det_cp, &num_det, &pz.c[n]);
        if (!rat_eq(&det_cp, ld_det)) {
            fail_case(cid, "CHARPOLY determinant mismatch vs LDLT");
        }
    }

    if (idx >= g_num_lines) fail_case(cid, "EOF at STURM_INERTIA");
    int st = split_line(g_lines[idx++]);
    if (st != 4 || strcmp(g_toks[0], "STURM_INERTIA") != 0) {
        fail_case(cid, "Malformed STURM_INERTIA");
    }
    int cl_p = parse_int_strict(g_toks[1]);
    int cl_z = parse_int_strict(g_toks[2]);
    int cl_m = parse_int_strict(g_toks[3]);
    int got_p = 0, got_z = 0, got_m = 0;
    sturm_habicht_inertia(&pz, &got_p, &got_z, &got_m);
    if (got_p != cl_p || got_z != cl_z || got_m != cl_m) {
        fail_case(cid, "Sturm-Habicht inertia mismatch");
    }
    if (has_ldlt && (got_p != ld_p || got_z != ld_z || got_m != ld_m)) {
        fail_case(cid, "Sturm-Habicht inertia != LDLT inertia");
    }

    *st_p_out = got_p;
    *st_z_out = got_z;
    *st_m_out = got_m;
    *idx_io = idx;
}

/* ========================================================================= */
/* Exact Rational Interval Arithmetic & Krawczyk Verifier                    */
/* ========================================================================= */

typedef struct {
    Rat lo;
    Rat hi;
} Iv;

static void iv_from_rat(Iv *out, const Rat *x) {
    rat_copy(&out->lo, x);
    rat_copy(&out->hi, x);
}

static void iv_add(Iv *out, const Iv *a, const Iv *b) {
    rat_add(&out->lo, &a->lo, &b->lo);
    rat_add(&out->hi, &a->hi, &b->hi);
}

static void iv_sub(Iv *out, const Iv *a, const Iv *b) {
    rat_sub(&out->lo, &a->lo, &b->hi);
    rat_sub(&out->hi, &a->hi, &b->lo);
}

static void iv_mul(Iv *out, const Iv *a, const Iv *b) {
    Rat p[4];
    rat_mul(&p[0], &a->lo, &b->lo);
    rat_mul(&p[1], &a->lo, &b->hi);
    rat_mul(&p[2], &a->hi, &b->lo);
    rat_mul(&p[3], &a->hi, &b->hi);
    Rat lo, hi;
    rat_copy(&lo, &p[0]);
    rat_copy(&hi, &p[0]);
    for (int i = 1; i < 4; ++i) {
        if (rat_cmp(&p[i], &lo) < 0) rat_copy(&lo, &p[i]);
        if (rat_cmp(&p[i], &hi) > 0) rat_copy(&hi, &p[i]);
    }
    rat_copy(&out->lo, &lo);
    rat_copy(&out->hi, &hi);
}

static void iv_abs_max(Rat *out, const Iv *a) {
    Rat al, ah;
    rat_abs(&al, &a->lo);
    rat_abs(&ah, &a->hi);
    if (rat_cmp(&al, &ah) >= 0) rat_copy(out, &al);
    else rat_copy(out, &ah);
}

/* Exact interval determinant via recursive Laplace expansion (d <= 6). */
static void iv_det_rec(Iv *out, Iv M[MAX_KW_DIM][MAX_KW_DIM], int d,
                       int row, int used_mask) {
    if (row == d) {
        Rat one;
        rat_from_i64(&one, 1);
        iv_from_rat(out, &one);
        return;
    }
    Rat z;
    rat_zero(&z);
    iv_from_rat(out, &z);
    int sgn = 1;
    for (int col = 0; col < d; ++col) {
        if (used_mask & (1 << col)) continue;
        Iv sub, prod;
        iv_det_rec(&sub, M, d, row + 1, used_mask | (1 << col));
        iv_mul(&prod, &M[row][col], &sub);
        if (sgn > 0) {
            iv_add(out, out, &prod);
        } else {
            iv_sub(out, out, &prod);
        }
        sgn = -sgn;
    }
}

/* Static Krawczyk arrays to stay light on stack */
static Rat g_kw_c[MAX_KW_DIM];
static Rat g_kw_g[MAX_KW_DIM][MAX_KW_DIM];
static Rat g_kw_H[MAX_KW_DIM][MAX_KW_DIM][MAX_KW_DIM];
static Rat g_kw_xc[MAX_KW_DIM];
static Rat g_kw_rad[MAX_KW_DIM];
static Rat g_kw_Y[MAX_KW_DIM][MAX_KW_DIM];
static Iv g_kw_X[MAX_KW_DIM];
static Iv g_kw_JX[MAX_KW_DIM][MAX_KW_DIM];
static Iv g_kw_Miv[MAX_KW_DIM][MAX_KW_DIM];

static void verify_acpf_krawczyk(const char *cid, int *idx_io, int bin64_flag,
                                 const char *verdict, int *is_safe_out) {
    int idx = *idx_io;
    if (idx >= g_num_lines) fail_case(cid, "EOF at KW_DIM");
    int dt = split_line(g_lines[idx++]);
    if (dt != 3 || strcmp(g_toks[0], "KW_DIM") != 0) fail_case(cid, "Malformed KW_DIM");
    int d = parse_int_strict(g_toks[1]);
    int exp_ds = parse_int_strict(g_toks[2]);
    if (d <= 0 || d > MAX_KW_DIM || (exp_ds != 1 && exp_ds != -1)) {
        fail_case(cid, "Invalid KW_DIM parameters");
    }

    int ct = split_line(g_lines[idx++]);
    if (ct != d + 1 || strcmp(g_toks[0], "KW_C") != 0) fail_case(cid, "Malformed KW_C");
    for (int i = 0; i < d; ++i) {
        rat_parse(&g_kw_c[i], g_toks[1 + i]);
        if (bin64_flag && !rat_is_exact_binary64(&g_kw_c[i])) fail_case(cid, "KW_C not bin64");
    }
    for (int i = 0; i < d; ++i) {
        int gt = split_line(g_lines[idx++]);
        if (gt != d + 1 || strcmp(g_toks[0], "KW_G") != 0) fail_case(cid, "Malformed KW_G");
        for (int j = 0; j < d; ++j) {
            rat_parse(&g_kw_g[i][j], g_toks[1 + j]);
            if (bin64_flag && !rat_is_exact_binary64(&g_kw_g[i][j])) fail_case(cid, "KW_G not bin64");
        }
    }
    for (int k = 0; k < d; ++k) {
        for (int i = 0; i < d; ++i) {
            int ht = split_line(g_lines[idx++]);
            if (ht != d + 1 || strcmp(g_toks[0], "KW_H") != 0) fail_case(cid, "Malformed KW_H");
            for (int j = 0; j < d; ++j) {
                rat_parse(&g_kw_H[k][i][j], g_toks[1 + j]);
                if (bin64_flag && !rat_is_exact_binary64(&g_kw_H[k][i][j])) fail_case(cid, "KW_H not bin64");
            }
        }
        for (int i = 0; i < d; ++i) {
            for (int j = i + 1; j < d; ++j) {
                if (!rat_eq(&g_kw_H[k][i][j], &g_kw_H[k][j][i])) {
                    fail_case(cid, "KW_H not symmetric");
                }
            }
        }
    }
    int xct = split_line(g_lines[idx++]);
    if (xct != d + 1 || strcmp(g_toks[0], "KW_XC") != 0) fail_case(cid, "Malformed KW_XC");
    for (int i = 0; i < d; ++i) rat_parse(&g_kw_xc[i], g_toks[1 + i]);

    int radt = split_line(g_lines[idx++]);
    if (radt != d + 1 || strcmp(g_toks[0], "KW_RAD") != 0) fail_case(cid, "Malformed KW_RAD");
    for (int i = 0; i < d; ++i) {
        rat_parse(&g_kw_rad[i], g_toks[1 + i]);
        if (g_kw_rad[i].num.sign <= 0) fail_case(cid, "KW_RAD must be > 0");
    }
    for (int i = 0; i < d; ++i) {
        int yt = split_line(g_lines[idx++]);
        if (yt != d + 1 || strcmp(g_toks[0], "KW_Y") != 0) fail_case(cid, "Malformed KW_Y");
        for (int j = 0; j < d; ++j) rat_parse(&g_kw_Y[i][j], g_toks[1 + j]);
    }

    /* Evaluate exact F(xc) = c + g*xc + 1/2 * xc^T H xc */
    Rat Fxc[MAX_KW_DIM];
    Rat half;
    bi_from_i64(&half.num, 1);
    bi_from_i64(&half.den, 2);
    for (int k = 0; k < d; ++k) {
        Rat acc;
        rat_copy(&acc, &g_kw_c[k]);
        for (int j = 0; j < d; ++j) {
            Rat p;
            rat_mul(&p, &g_kw_g[k][j], &g_kw_xc[j]);
            rat_add(&acc, &acc, &p);
        }
        Rat qsum;
        rat_zero(&qsum);
        for (int i = 0; i < d; ++i) {
            for (int j = 0; j < d; ++j) {
                if (bi_is_zero(&g_kw_H[k][i][j].num)) continue;
                Rat p1, p2;
                rat_mul(&p1, &g_kw_H[k][i][j], &g_kw_xc[i]);
                rat_mul(&p2, &p1, &g_kw_xc[j]);
                rat_add(&qsum, &qsum, &p2);
            }
        }
        rat_mul(&qsum, &qsum, &half);
        rat_add(&Fxc[k], &acc, &qsum);
    }

    /* Box X = [xc - rad, xc + rad] */
    for (int i = 0; i < d; ++i) {
        rat_sub(&g_kw_X[i].lo, &g_kw_xc[i], &g_kw_rad[i]);
        rat_add(&g_kw_X[i].hi, &g_kw_xc[i], &g_kw_rad[i]);
    }

    /* Interval Jacobian J(X)_{k,i} = g_{k,i} + sum_j H_{k,i,j} X_j */
    for (int k = 0; k < d; ++k) {
        for (int i = 0; i < d; ++i) {
            iv_from_rat(&g_kw_JX[k][i], &g_kw_g[k][i]);
            for (int j = 0; j < d; ++j) {
                if (bi_is_zero(&g_kw_H[k][i][j].num)) continue;
                Iv hij, prod;
                iv_from_rat(&hij, &g_kw_H[k][i][j]);
                iv_mul(&prod, &hij, &g_kw_X[j]);
                iv_add(&g_kw_JX[k][i], &g_kw_JX[k][i], &prod);
            }
        }
    }

    /* M_iv = I - Y * J(X) */
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < d; ++j) {
            Rat z;
            rat_zero(&z);
            Iv acc;
            iv_from_rat(&acc, &z);
            for (int k = 0; k < d; ++k) {
                if (bi_is_zero(&g_kw_Y[i][k].num)) continue;
                Iv yik, prod;
                iv_from_rat(&yik, &g_kw_Y[i][k]);
                iv_mul(&prod, &yik, &g_kw_JX[k][j]);
                iv_add(&acc, &acc, &prod);
            }
            Rat diag;
            rat_from_i64(&diag, i == j ? 1 : 0);
            Iv diag_iv;
            iv_from_rat(&diag_iv, &diag);
            iv_sub(&g_kw_Miv[i][j], &diag_iv, &acc);
        }
    }

    /* Check contraction kappa_i < 1 and Krawczyk self-mapping rho_i < rad_i */
    Rat one;
    rat_from_i64(&one, 1);
    for (int i = 0; i < d; ++i) {
        Rat kappa_i;
        rat_zero(&kappa_i);
        for (int j = 0; j < d; ++j) {
            Rat mabs;
            iv_abs_max(&mabs, &g_kw_Miv[i][j]);
            rat_add(&kappa_i, &kappa_i, &mabs);
        }
        if (rat_cmp(&kappa_i, &one) >= 0) {
            fail_case(cid, "Krawczyk contraction failed (kappa >= 1)");
        }
        Rat yfi;
        rat_zero(&yfi);
        for (int k = 0; k < d; ++k) {
            Rat p;
            rat_mul(&p, &g_kw_Y[i][k], &Fxc[k]);
            rat_add(&yfi, &yfi, &p);
        }
        Rat yfi_abs;
        rat_abs(&yfi_abs, &yfi);
        Rat mrad;
        rat_zero(&mrad);
        for (int j = 0; j < d; ++j) {
            Rat mabs, p;
            iv_abs_max(&mabs, &g_kw_Miv[i][j]);
            rat_mul(&p, &mabs, &g_kw_rad[j]);
            rat_add(&mrad, &mrad, &p);
        }
        Rat rho_i;
        rat_add(&rho_i, &yfi_abs, &mrad);
        if (rat_cmp(&rho_i, &g_kw_rad[i]) >= 0) {
            fail_case(cid, "Krawczyk box self-mapping failed (rho >= rad)");
        }
    }

    /* Check interval Jacobian determinant sign throughout box X */
    Iv det_iv;
    iv_det_rec(&det_iv, g_kw_JX, d, 0, 0);
    if (exp_ds > 0) {
        if (det_iv.lo.num.sign <= 0) fail_case(cid, "Krawczyk det(J(X)) not strictly positive");
        if (strcmp(verdict, "SAFE_STABLE_BRANCH") != 0) fail_case(cid, "Krawczyk safe verdict mismatch");
        *is_safe_out = 1;
    } else {
        if (det_iv.hi.num.sign >= 0) fail_case(cid, "Krawczyk det(J(X)) not strictly negative");
        if (strcmp(verdict, "UNSAFE_UNSTABLE_BRANCH") != 0) fail_case(cid, "Krawczyk unsafe verdict mismatch");
        *is_safe_out = 0;
    }

    *idx_io = idx;
}

/* ========================================================================= */
/* Orbital Conjunction Polynomial Builder & Verifier                         */
/* ========================================================================= */

static void quad_dot_s(Rat *out, const Rat u[3], Rat S[3][3], const Rat v[3]) {
    rat_zero(out);
    for (int i = 0; i < 3; ++i) {
        if (bi_is_zero(&u[i].num)) continue;
        for (int j = 0; j < 3; ++j) {
            if (bi_is_zero(&v[j].num) || bi_is_zero(&S[i][j].num)) continue;
            Rat p1, p2;
            rat_mul(&p1, &u[i], &S[i][j]);
            rat_mul(&p2, &p1, &v[j]);
            rat_add(out, out, &p2);
        }
    }
}

static void verify_orbital(const char *cid, int *idx_io, int bin64_flag,
                           const char *verdict, int *is_safe_out) {
    int idx = *idx_io;
    int wt = split_line(g_lines[idx++]);
    if (wt != 4 || strcmp(g_toks[0], "ORB_WINDOW") != 0) fail_case(cid, "Malformed ORB_WINDOW");
    Rat t0, t1, R2;
    rat_parse(&t0, g_toks[1]);
    rat_parse(&t1, g_toks[2]);
    rat_parse(&R2, g_toks[3]);
    if (rat_cmp(&t0, &t1) >= 0 || R2.num.sign <= 0) fail_case(cid, "Invalid ORB_WINDOW");
    if (bin64_flag && !rat_is_exact_binary64(&R2)) fail_case(cid, "ORB R2 not bin64");

    static const char *TAGS[6] = {"ORB_R1", "ORB_V1", "ORB_A1", "ORB_R2", "ORB_V2", "ORB_A2"};
    Rat vecs[6][3];
    for (int k = 0; k < 6; ++k) {
        int vt = split_line(g_lines[idx++]);
        if (vt != 4 || strcmp(g_toks[0], TAGS[k]) != 0) fail_case(cid, "Malformed ORB vector");
        for (int i = 0; i < 3; ++i) {
            rat_parse(&vecs[k][i], g_toks[1 + i]);
            if (bin64_flag && !rat_is_exact_binary64(&vecs[k][i])) {
                fail_case(cid, "ORB kinematics entry not bin64");
            }
        }
    }

    int is_d = 0, sn = 0;
    parse_matrix_stream(cid, &idx, "SIGMA", bin64_flag, &is_d, &sn);
    if (sn != 3) fail_case(cid, "SIGMA must be 3x3");
    Rat Sigma[3][3];
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            rat_copy(&Sigma[i][j], &g_mat[i][j]);
        }
    }
    int sp = 0, sz = 0, sm = 0;
    parse_and_verify_ldlt(cid, &idx, 3, &sp, &sz, &sm, NULL);
    if (sp != 3 || sz != 0 || sm != 0) fail_case(cid, "SIGMA not strictly SPD");

    int is_d2 = 0, sn2 = 0;
    parse_matrix_stream(cid, &idx, "SINV", 0, &is_d2, &sn2);
    if (sn2 != 3) fail_case(cid, "SINV must be 3x3");
    Rat Sinv[3][3];
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            rat_copy(&Sinv[i][j], &g_mat[i][j]);
        }
    }
    /* Verify Sigma * Sinv == I_3 */
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            Rat acc;
            rat_zero(&acc);
            for (int k = 0; k < 3; ++k) {
                Rat p;
                rat_mul(&p, &Sigma[i][k], &Sinv[k][j]);
                rat_add(&acc, &acc, &p);
            }
            Rat exp;
            rat_from_i64(&exp, i == j ? 1 : 0);
            if (!rat_eq(&acc, &exp)) fail_case(cid, "Sigma * Sinv != I");
        }
    }

    /* Build exact rational polynomial q_poly_q[0..4] for Q(t) - R^2
     * with quadratic Taylor trajectory r_k(t) = r_k0 + v_k * t + a_k * t^2. */
    Rat dr0[3], dv[3], da[3], two;
    rat_from_i64(&two, 2);
    for (int i = 0; i < 3; ++i) {
        rat_sub(&dr0[i], &vecs[0][i], &vecs[3][i]);
        rat_sub(&dv[i], &vecs[1][i], &vecs[4][i]);
        rat_sub(&da[i], &vecs[2][i], &vecs[5][i]);
    }
    Rat qp[5], t1_r, t2_r;
    quad_dot_s(&t1_r, dr0, Sinv, dr0);
    rat_sub(&qp[0], &t1_r, &R2);

    quad_dot_s(&t1_r, dr0, Sinv, dv);
    rat_mul(&qp[1], &two, &t1_r);

    quad_dot_s(&t1_r, dv, Sinv, dv);
    quad_dot_s(&t2_r, dr0, Sinv, da);
    rat_mul(&t2_r, &two, &t2_r);
    rat_add(&qp[2], &t1_r, &t2_r);

    quad_dot_s(&t1_r, dv, Sinv, da);
    rat_mul(&qp[3], &two, &t1_r);

    quad_dot_s(&qp[4], da, Sinv, da);

    int qp_deg = 4;
    while (qp_deg > 0 && bi_is_zero(&qp[qp_deg].num)) {
        qp_deg--;
    }

    int qt = split_line(g_lines[idx++]);
    if (qt < 4 || strcmp(g_toks[0], "ORB_QPOLY") != 0) fail_case(cid, "Malformed ORB_QPOLY");
    int qdeg = parse_int_strict(g_toks[1]);
    if (qdeg != qp_deg || qt != qdeg + 3 || qdeg > 4) fail_case(cid, "ORB_QPOLY degree mismatch");
    PolyZ qz;
    qz.deg = qdeg;
    int has_scale = 0;
    Rat scale;
    rat_zero(&scale);
    for (int k = 0; k <= qdeg; ++k) {
        bi_parse(&qz.c[k], g_toks[2 + k], strlen(g_toks[2 + k]));
        if (bi_is_zero(&qp[k].num)) {
            if (!bi_is_zero(&qz.c[k])) fail_case(cid, "ORB_QPOLY nonzero coeff mismatch");
        } else {
            if (bi_is_zero(&qz.c[k])) fail_case(cid, "ORB_QPOLY zero coeff mismatch");
            Rat cz_r, ratio;
            bi_copy(&cz_r.num, &qz.c[k]);
            bi_from_i64(&cz_r.den, 1);
            rat_div(&ratio, &cz_r, &qp[k]);
            if (!has_scale) {
                if (ratio.num.sign <= 0) fail_case(cid, "ORB_QPOLY flipped sign");
                rat_copy(&scale, &ratio);
                has_scale = 1;
            } else if (!rat_eq(&ratio, &scale)) {
                fail_case(cid, "ORB_QPOLY ratio mismatch");
            }
        }
    }

    int ow = split_line(g_lines[idx++]);
    if (ow != 5 || strcmp(g_toks[0], "ORB_WITNESS") != 0) fail_case(cid, "Malformed ORB_WITNESS");
    int has_wit = parse_int_strict(g_toks[1]);
    Rat wit_t;
    rat_parse(&wit_t, g_toks[2]);
    int claimed_roots = parse_int_strict(g_toks[3]);
    int chk_grid = parse_int_strict(g_toks[4]);

    int got_roots = sturm_roots_mult_open(&qz, 0, &t0, 0, &t1);
    if (got_roots != claimed_roots) fail_case(cid, "Orbital Sturm root count mismatch");

    if (strcmp(verdict, "UNSAFE_BREACH") == 0) {
        if (has_wit != 1 || rat_cmp(&wit_t, &t0) < 0 || rat_cmp(&wit_t, &t1) > 0) {
            fail_case(cid, "Invalid orbital breach witness time");
        }
        if (pz_eval_sign_rat(&qz, &wit_t) >= 0) {
            fail_case(cid, "Orbital breach witness has q(t*) >= 0");
        }
        if (chk_grid) {
            int64_t i0 = 0, i1 = 0;
            if (!bi_is_one(&t0.den) || !bi_is_one(&t1.den) ||
                !bi_to_i64(&t0.num, &i0) || !bi_to_i64(&t1.num, &i1)) {
                fail_case(cid, "Integer grid check requires integer endpoints");
            }
            for (int64_t tk = i0; tk <= i1; ++tk) {
                Rat rtk;
                rat_from_i64(&rtk, tk);
                if (pz_eval_sign_rat(&qz, &rtk) <= 0) {
                    fail_case(cid, "Orbital integer grid point not strictly safe");
                }
            }
        }
        *is_safe_out = 0;
    } else if (strcmp(verdict, "SAFE_CONTINUOUS_WINDOW") == 0) {
        if (has_wit != 0) fail_case(cid, "Safe orbital case must have has_wit == 0");
        if (pz_eval_sign_rat(&qz, &t0) <= 0 || pz_eval_sign_rat(&qz, &t1) <= 0) {
            fail_case(cid, "Safe orbital endpoints not strictly positive");
        }
        if (got_roots != 0) fail_case(cid, "Safe orbital window contains a root");
        *is_safe_out = 1;
    } else {
        fail_case(cid, "Unknown orbital verdict");
    }

    *idx_io = idx;
}

/* ========================================================================= */
/* Main Certificate Driver                                                   */
/* ========================================================================= */

int main(int argc, char **argv) {
    const char *path = (argc >= 2) ? argv[1] : "atlas_certificate.txt";
    FILE *fp = fopen(path, "rb");
    if (fp == NULL) {
        fail_msg("Cannot open certificate file");
    }
    size_t nread = fread(g_raw_buf, 1, MAX_CERT_BYTES + 1, fp);
    fclose(fp);
    if (nread == 0 || nread > MAX_CERT_BYTES) {
        fail_msg("Certificate file empty or exceeds maximum size");
    }

    /* Strict ASCII + LF-only check (reject CR, NUL, non-ASCII). */
    for (size_t i = 0; i < nread; ++i) {
        uint8_t ch = g_raw_buf[i];
        if (ch == '\r' || ch == 0u || ch >= 128u) {
            fail_msg("Non-ASCII, NUL, or CRLF byte in certificate");
        }
    }
    if (g_raw_buf[nread - 1] != '\n') {
        fail_msg("Certificate must terminate with LF");
    }

    /* Locate last line (`SHA256 <hex>`) and verify SHA-256 over all preceding bytes. */
    size_t pos = nread - 1;
    while (pos > 0 && g_raw_buf[pos - 1] != '\n') {
        pos--;
    }
    if (pos == 0) {
        fail_msg("Certificate too short for SHA256 footer");
    }
    size_t footer_len = (nread - 1) - pos;
    if (footer_len != 71 || memcmp(g_raw_buf + pos, "SHA256 ", 7) != 0) {
        fail_msg("Malformed SHA256 footer");
    }
    char expected_sha[65];
    memcpy(expected_sha, g_raw_buf + pos + 7, 64);
    expected_sha[64] = '\0';
    for (int i = 0; i < 64; ++i) {
        char c = expected_sha[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) {
            fail_msg("Non-lowercase-hex char in SHA256 footer");
        }
    }
    char got_sha[65];
    sha256_hex(g_raw_buf, pos, got_sha);
    if (strcmp(got_sha, expected_sha) != 0) {
        fail_msg("SHA256 digest mismatch");
    }

    /* Split body [0..pos) into lines in-place. */
    g_num_lines = 0;
    size_t line_start = 0;
    for (size_t i = 0; i < pos; ++i) {
        if (g_raw_buf[i] == '\n') {
            g_raw_buf[i] = '\0';
            if (g_num_lines >= MAX_LINES) {
                fail_msg("Too many lines in certificate");
            }
            g_lines[g_num_lines++] = (char *)(g_raw_buf + line_start);
            line_start = i + 1;
        }
    }
    if (g_num_lines < 3) {
        fail_msg("Too few lines in certificate body");
    }
    if (strcmp(g_lines[0], "BINARY64_CLIFF_ATLAS_CERT_V1") != 0) {
        fail_msg("Invalid certificate header");
    }
    int ct = split_line(g_lines[1]);
    if (ct != 2 || strcmp(g_toks[0], "CASE_COUNT") != 0) {
        fail_msg("Malformed CASE_COUNT");
    }
    int case_count = parse_int_strict(g_toks[1]);
    if (case_count <= 0 || case_count > MAX_CASES) {
        fail_msg("CASE_COUNT out of bounds");
    }

    int idx = 2;
    int safe_count = 0;
    int unsafe_count = 0;
    int kkt_count = 0;
    int bin64_exact_count = 0;
    int sturm_checks = 0;
    int ldlt_checks = 0;
    int krawczyk_checks = 0;

    for (int ci = 0; ci < case_count; ++ci) {
        if (idx >= g_num_lines) fail_msg("Unexpected EOF before CASE header");
        int ht = split_line(g_lines[idx++]);
        if (ht != 6 || strcmp(g_toks[0], "CASE") != 0) {
            fail_msg("Malformed CASE header");
        }
        char cid[MAX_ID_LEN], domain[64], kind[64], verdict[64];
        if (strlen(g_toks[1]) >= sizeof(cid) || strlen(g_toks[2]) >= sizeof(domain) ||
            strlen(g_toks[3]) >= sizeof(kind) || strlen(g_toks[4]) >= sizeof(verdict)) {
            fail_msg("CASE header field too long");
        }
        strcpy(cid, g_toks[1]);
        strcpy(domain, g_toks[2]);
        strcpy(kind, g_toks[3]);
        strcpy(verdict, g_toks[4]);
        int bin64_flag = parse_int_strict(g_toks[5]);
        if (bin64_flag != 0 && bin64_flag != 1) {
            fail_case(cid, "bin64_exact flag must be 0 or 1");
        }
        for (int s = 0; s < g_seen_count; ++s) {
            if (strcmp(g_seen_ids[s], cid) == 0) {
                fail_case(cid, "Duplicate case ID");
            }
        }
        strcpy(g_seen_ids[g_seen_count++], cid);
        if (bin64_flag == 1) bin64_exact_count++;
        bump_count(g_domain_counts, &g_num_domains, 32, domain);
        bump_count(g_kind_counts, &g_num_kinds, 32, kind);

        if (strcmp(kind, "DC_MMATRIX_SPANNING") == 0) {
            if (strcmp(verdict, "SAFE_SPD") != 0) fail_case(cid, "Unexpected DC verdict");
            int nt = split_line(g_lines[idx++]);
            if (nt != 3 || strcmp(g_toks[0], "DC_NBUS") != 0) fail_case(cid, "Malformed DC_NBUS");
            int n_bus = parse_int_strict(g_toks[1]);
            int n_edges = parse_int_strict(g_toks[2]);
            if (n_bus < 2 || n_bus > MAX_DC_BUS || n_edges < n_bus - 1 || n_edges > MAX_DC_EDGES) {
                fail_case(cid, "DC bus/edge count out of bounds");
            }
            int pt = split_line(g_lines[idx++]);
            if (pt != n_bus + 1 || strcmp(g_toks[0], "DC_PARENTS") != 0) {
                fail_case(cid, "Malformed DC_PARENTS");
            }
            for (int i = 0; i < n_bus; ++i) {
                g_dc_parents[i] = parse_int_strict(g_toks[1 + i]);
            }
            if (g_dc_parents[0] != 0) fail_case(cid, "Slack parent must be 0");
            for (int e = 0; e < n_edges; ++e) {
                int et = split_line(g_lines[idx++]);
                if (et != 4 || strcmp(g_toks[0], "DC_EDGE") != 0) fail_case(cid, "Malformed DC_EDGE");
                int u = parse_int_strict(g_toks[1]);
                int v = parse_int_strict(g_toks[2]);
                rat_parse(&g_dc_w[e], g_toks[3]);
                if (u < 0 || u >= n_bus || v < 0 || v >= n_bus || u == v) {
                    fail_case(cid, "Invalid DC edge endpoints");
                }
                if (g_dc_w[e].num.sign <= 0) fail_case(cid, "DC edge susceptance must be > 0");
                if (bin64_flag && !rat_is_exact_binary64(&g_dc_w[e])) {
                    fail_case(cid, "DC edge weight not exact binary64");
                }
                g_dc_u[e] = u;
                g_dc_v[e] = v;
            }
            for (int node = 1; node < n_bus; ++node) {
                int par = g_dc_parents[node];
                if (par < 0 || par >= n_bus || par == node) fail_case(cid, "Invalid DC parent");
                int found = 0;
                for (int e = 0; e < n_edges; ++e) {
                    if ((g_dc_u[e] == node && g_dc_v[e] == par) ||
                        (g_dc_u[e] == par && g_dc_v[e] == node)) {
                        found = 1;
                        break;
                    }
                }
                if (!found) fail_case(cid, "DC parent edge missing");
                int cur = node;
                int steps = 0;
                while (cur != 0) {
                    cur = g_dc_parents[cur];
                    steps++;
                    if (steps > n_bus) fail_case(cid, "Cycle in DC spanning tree");
                }
            }
            safe_count++;

        } else if (strcmp(kind, "SYM_INDEF_WITNESS") == 0) {
            if (strcmp(verdict, "UNSAFE_UNSTABLE") != 0) fail_case(cid, "Unexpected indef verdict");
            int is_d = 0, n = 0;
            parse_matrix_stream(cid, &idx, "MAT", bin64_flag, &is_d, &n);
            int wt = split_line(g_lines[idx++]);
            if (wt != n + 1 || strcmp(g_toks[0], "WITNESS") != 0) fail_case(cid, "Malformed WITNESS");
            for (int i = 0; i < n; ++i) {
                bi_parse(&g_witness[i], g_toks[1 + i], strlen(g_toks[1 + i]));
            }
            Rat qf;
            eval_quad_form(is_d, n, g_witness, &qf);
            if (qf.num.sign >= 0) fail_case(cid, "Negative witness failed v^T A v < 0");

            int hl = split_line(g_lines[idx++]);
            if (hl != 2 || strcmp(g_toks[0], "HAS_LDLT") != 0) fail_case(cid, "Malformed HAS_LDLT");
            int has_ldlt = parse_int_strict(g_toks[1]);
            int ld_p = 0, ld_z = 0, ld_m = 0;
            Rat ld_det;
            rat_zero(&ld_det);
            if (has_ldlt == 1) {
                parse_and_verify_ldlt(cid, &idx, n, &ld_p, &ld_z, &ld_m, &ld_det);
                if (ld_m < 1) fail_case(cid, "Indefinite LDLT has n_neg == 0");
                ldlt_checks++;
            } else if (has_ldlt != 0) {
                fail_case(cid, "Invalid HAS_LDLT flag");
            }

            int hs = split_line(g_lines[idx++]);
            if (hs != 2 || strcmp(g_toks[0], "HAS_STURM") != 0) fail_case(cid, "Malformed HAS_STURM");
            int has_sturm = parse_int_strict(g_toks[1]);
            if (has_sturm == 1) {
                int st_p = 0, st_z = 0, st_m = 0;
                verify_charpoly_and_sturm(cid, &idx, n, has_ldlt, ld_p, ld_z, ld_m,
                                          has_ldlt ? &ld_det : NULL, &st_p, &st_z, &st_m);
                if (st_m < 1) fail_case(cid, "Indefinite Sturm has n_neg == 0");
                sturm_checks++;
            } else if (has_sturm != 0) {
                fail_case(cid, "Invalid HAS_STURM flag");
            }
            unsafe_count++;

        } else if (strcmp(kind, "SYM_SPD_LDLT") == 0) {
            if (strcmp(verdict, "SAFE_SPD") != 0) fail_case(cid, "Unexpected SPD verdict");
            int is_d = 0, n = 0;
            parse_matrix_stream(cid, &idx, "MAT", bin64_flag, &is_d, &n);
            int ld_p = 0, ld_z = 0, ld_m = 0;
            Rat ld_det;
            parse_and_verify_ldlt(cid, &idx, n, &ld_p, &ld_z, &ld_m, &ld_det);
            if (ld_p != n || ld_z != 0 || ld_m != 0) fail_case(cid, "Matrix not strictly SPD");
            ldlt_checks++;

            int hs = split_line(g_lines[idx++]);
            if (hs != 2 || strcmp(g_toks[0], "HAS_STURM") != 0) fail_case(cid, "Malformed HAS_STURM");
            int has_sturm = parse_int_strict(g_toks[1]);
            if (has_sturm == 1) {
                int st_p = 0, st_z = 0, st_m = 0;
                verify_charpoly_and_sturm(cid, &idx, n, 1, ld_p, ld_z, ld_m, &ld_det,
                                          &st_p, &st_z, &st_m);
                if (st_p != n || st_z != 0 || st_m != 0) fail_case(cid, "Sturm SPD mismatch");
                sturm_checks++;
            } else if (has_sturm != 0) {
                fail_case(cid, "Invalid HAS_STURM flag");
            }
            safe_count++;

        } else if (strcmp(kind, "SYM_KKT_INERTIA") == 0) {
            int is_d = 0, n = 0;
            parse_matrix_stream(cid, &idx, "MAT", bin64_flag, &is_d, &n);
            int ld_p = 0, ld_z = 0, ld_m = 0;
            Rat ld_det;
            parse_and_verify_ldlt(cid, &idx, n, &ld_p, &ld_z, &ld_m, &ld_det);
            ldlt_checks++;

            char exp_v[64];
            snprintf(exp_v, sizeof(exp_v), "INERTIA_%d_%d_%d", ld_p, ld_z, ld_m);
            if (strcmp(verdict, exp_v) != 0) fail_case(cid, "KKT verdict inertia mismatch");

            int st_p = 0, st_z = 0, st_m = 0;
            verify_charpoly_and_sturm(cid, &idx, n, 1, ld_p, ld_z, ld_m, &ld_det,
                                      &st_p, &st_z, &st_m);
            sturm_checks++;

            int nw = split_line(g_lines[idx++]);
            if (nw != n + 1 || strcmp(g_toks[0], "NULL_WITNESS") != 0) {
                fail_case(cid, "Malformed NULL_WITNESS");
            }
            for (int i = 0; i < n; ++i) {
                bi_parse(&g_witness[i], g_toks[1 + i], strlen(g_toks[1 + i]));
            }
            if (!bi_is_zero(&g_witness[n - 1])) {
                fail_case(cid, "KKT null witness multiplier coord must be 0");
            }
            Rat bv;
            rat_zero(&bv);
            for (int j = 0; j < n - 1; ++j) {
                Rat vj, prod;
                bi_copy(&vj.num, &g_witness[j]);
                bi_from_i64(&vj.den, 1);
                rat_mul(&prod, &g_mat[n - 1][j], &vj);
                rat_add(&bv, &bv, &prod);
            }
            if (!bi_is_zero(&bv.num)) fail_case(cid, "KKT null witness violates B*v == 0");
            Rat qf;
            eval_quad_form(is_d, n, g_witness, &qf);
            if (qf.num.sign >= 0) fail_case(cid, "KKT null witness failed v^T K v < 0");
            kkt_count++;

        } else if (strcmp(kind, "LINEAR_SOLVE_SIGN") == 0) {
            int is_d = 0, n = 0;
            parse_matrix_stream(cid, &idx, "MAT", bin64_flag, &is_d, &n);
            int ld_p = 0, ld_z = 0, ld_m = 0;
            parse_and_verify_ldlt(cid, &idx, n, &ld_p, &ld_z, &ld_m, NULL);
            if (ld_z != 0) fail_case(cid, "Linear solve matrix must be nonsingular");
            ldlt_checks++;

            int rt = split_line(g_lines[idx++]);
            if (rt != n + 1 || strcmp(g_toks[0], "RHS") != 0) fail_case(cid, "Malformed RHS");
            for (int i = 0; i < n; ++i) {
                rat_parse(&g_rhs[i], g_toks[1 + i]);
                if (bin64_flag && !rat_is_exact_binary64(&g_rhs[i])) {
                    fail_case(cid, "RHS entry not exact binary64");
                }
            }
            int st = split_line(g_lines[idx++]);
            if (st != n + 1 || strcmp(g_toks[0], "SOL") != 0) fail_case(cid, "Malformed SOL");
            for (int i = 0; i < n; ++i) rat_parse(&g_sol[i], g_toks[1 + i]);

            int tt = split_line(g_lines[idx++]);
            if (tt != 3 || strcmp(g_toks[0], "TARGET_SIGN") != 0) fail_case(cid, "Malformed TARGET_SIGN");
            int t_idx = parse_int_strict(g_toks[1]);
            int exp_s = parse_int_strict(g_toks[2]);
            if (t_idx < 0 || t_idx >= n || (exp_s != -1 && exp_s != 1)) {
                fail_case(cid, "Invalid TARGET_SIGN");
            }
            for (int i = 0; i < n; ++i) {
                Rat acc;
                rat_zero(&acc);
                for (int j = 0; j < n; ++j) {
                    Rat prod;
                    rat_mul(&prod, &g_mat[i][j], &g_sol[j]);
                    rat_add(&acc, &acc, &prod);
                }
                if (!rat_eq(&acc, &g_rhs[i])) fail_case(cid, "Linear solve A*x != b");
            }
            if (g_sol[t_idx].num.sign != exp_s) fail_case(cid, "Linear solve sign mismatch");
            unsafe_count++;

        } else if (strcmp(kind, "ACPF_KRAWCZYK") == 0) {
            int is_safe = 0;
            verify_acpf_krawczyk(cid, &idx, bin64_flag, verdict, &is_safe);
            krawczyk_checks++;
            if (is_safe) safe_count++;
            else unsafe_count++;

        } else if (strcmp(kind, "ACPF_PAST_NOSE") == 0) {
            if (strcmp(verdict, "UNSAFE_PAST_NOSE") != 0) fail_case(cid, "Unexpected past-nose verdict");
            int nt = split_line(g_lines[idx++]);
            if (nt != 4 || strcmp(g_toks[0], "NOSE_PARAMS") != 0) fail_case(cid, "Malformed NOSE_PARAMS");
            Rat B_v, PL_v, QL_v;
            rat_parse(&B_v, g_toks[1]);
            rat_parse(&PL_v, g_toks[2]);
            rat_parse(&QL_v, g_toks[3]);
            if (B_v.num.sign <= 0) fail_case(cid, "Susceptance B must be positive");
            if (bin64_flag && (!rat_is_exact_binary64(&B_v) || !rat_is_exact_binary64(&PL_v) ||
                               !rat_is_exact_binary64(&QL_v))) {
                fail_case(cid, "Past-nose parameters not exact binary64");
            }
            Rat p_b, p_b2, q_b, sum, four, four_s, one, disc;
            rat_div(&p_b, &PL_v, &B_v);
            rat_mul(&p_b2, &p_b, &p_b);
            rat_div(&q_b, &QL_v, &B_v);
            rat_add(&sum, &p_b2, &q_b);
            rat_from_i64(&four, 4);
            rat_mul(&four_s, &four, &sum);
            rat_from_i64(&one, 1);
            rat_sub(&disc, &one, &four_s);
            if (disc.num.sign >= 0) fail_case(cid, "Past-nose discriminant not strictly negative");
            unsafe_count++;

        } else if (strcmp(kind, "ORBITAL_CONJUNCTION") == 0) {
            int is_safe = 0;
            verify_orbital(cid, &idx, bin64_flag, verdict, &is_safe);
            ldlt_checks++;
            sturm_checks++;
            if (is_safe) safe_count++;
            else unsafe_count++;

        } else {
            fail_case(cid, "Unknown case kind");
        }

        if (idx >= g_num_lines || strcmp(g_lines[idx], "END_CASE") != 0) {
            fail_case(cid, "Missing END_CASE");
        }
        idx++;
    }

    if (idx != g_num_lines) {
        fail_msg("Trailing data after last case");
    }

    sort_counts(g_domain_counts, g_num_domains);
    sort_counts(g_kind_counts, g_num_kinds);

    /* Emit byte-identical canonical JSON summary */
    printf("{\"bin64_exact_cases\":%d,\"case_count\":%d,\"cert_sha256\":\"%s\",\"domains\":{",
           bin64_exact_count, case_count, expected_sha);
    for (int i = 0; i < g_num_domains; ++i) {
        if (i > 0) putchar(',');
        printf("\"%s\":%d", g_domain_counts[i].key, g_domain_counts[i].count);
    }
    printf("},\"kinds\":{");
    for (int i = 0; i < g_num_kinds; ++i) {
        if (i > 0) putchar(',');
        printf("\"%s\":%d", g_kind_counts[i].key, g_kind_counts[i].count);
    }
    printf("},\"kkt_cases\":%d,\"krawczyk_checks\":%d,\"ldlt_checks\":%d,"
           "\"safe_cases\":%d,\"status\":\"PASS\",\"sturm_checks\":%d,\"unsafe_cases\":%d}\n",
           kkt_count, krawczyk_checks, ldlt_checks, safe_count, sturm_checks, unsafe_count);
    return 0;
}
