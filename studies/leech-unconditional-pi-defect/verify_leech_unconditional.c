/* SPDX-License-Identifier: Apache-2.0
 * Clean-room C11 exact-integer verifier for the unconditional Leech minimal-shell pi-defect.
 *
 * Zero floating-point arithmetic, zero external dependencies, deterministic canonical JSON
 * and self-contained FIPS 180-4 SHA-256 matching verify_leech_unconditional.py byte-for-byte.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;

#define SHELL_SIZE 196560u
#define GOLAY_SIZE 4096u
#define OCTAD_SIZE 759u

static void fail(const char *msg) {
    fprintf(stderr, "VERIFICATION FAILED: %s\n", msg);
    exit(1);
}

static void check(bool cond, const char *msg) {
    if (!cond) {
        fail(msg);
    }
}

/* ---------- Self-contained FIPS 180-4 SHA-256 ---------- */

typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t buf[64];
    size_t buflen;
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

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_transform(Sha256Ctx *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)block[4 * i] << 24) |
               ((uint32_t)block[4 * i + 1] << 16) |
               ((uint32_t)block[4 * i + 2] << 8) |
               ((uint32_t)block[4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7u) ^ rotr32(w[i - 15], 18u) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17u) ^ rotr32(w[i - 2], 19u) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint32_t a = ctx->state[0];
    uint32_t b = ctx->state[1];
    uint32_t c = ctx->state[2];
    uint32_t d = ctx->state[3];
    uint32_t e = ctx->state[4];
    uint32_t f = ctx->state[5];
    uint32_t g = ctx->state[6];
    uint32_t h = ctx->state[7];

    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    ctx->state[0] += a;
    ctx->state[1] += b;
    ctx->state[2] += c;
    ctx->state[3] += d;
    ctx->state[4] += e;
    ctx->state[5] += f;
    ctx->state[6] += g;
    ctx->state[7] += h;
}

static void sha256_init(Sha256Ctx *ctx) {
    ctx->state[0] = 0x6a09e667u;
    ctx->state[1] = 0xbb67ae85u;
    ctx->state[2] = 0x3c6ef372u;
    ctx->state[3] = 0xa54ff53au;
    ctx->state[4] = 0x510e527fu;
    ctx->state[5] = 0x9b05688cu;
    ctx->state[6] = 0x1f83d9abu;
    ctx->state[7] = 0x5be0cd19u;
    ctx->bitlen = 0;
    ctx->buflen = 0;
}

static void sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        ctx->buf[ctx->buflen++] = data[i];
        if (ctx->buflen == 64) {
            sha256_transform(ctx, ctx->buf);
            ctx->bitlen += 512u;
            ctx->buflen = 0;
        }
    }
}

static void sha256_final(Sha256Ctx *ctx, uint8_t out[32]) {
    uint64_t total_bits = ctx->bitlen + (uint64_t)ctx->buflen * 8u;
    ctx->buf[ctx->buflen++] = 0x80u;
    if (ctx->buflen > 56) {
        while (ctx->buflen < 64) {
            ctx->buf[ctx->buflen++] = 0;
        }
        sha256_transform(ctx, ctx->buf);
        ctx->buflen = 0;
    }
    while (ctx->buflen < 56) {
        ctx->buf[ctx->buflen++] = 0;
    }
    for (int i = 0; i < 8; ++i) {
        ctx->buf[56 + i] = (uint8_t)((total_bits >> (56 - 8 * i)) & 0xFFu);
    }
    sha256_transform(ctx, ctx->buf);
    for (int i = 0; i < 8; ++i) {
        out[4 * i] = (uint8_t)((ctx->state[i] >> 24) & 0xFFu);
        out[4 * i + 1] = (uint8_t)((ctx->state[i] >> 16) & 0xFFu);
        out[4 * i + 2] = (uint8_t)((ctx->state[i] >> 8) & 0xFFu);
        out[4 * i + 3] = (uint8_t)(ctx->state[i] & 0xFFu);
    }
}

/* ---------- Dynamic string buffer & exact integer helpers ---------- */

typedef struct {
    char *data;
    size_t len;
    size_t cap;
} StrBuf;

static void sb_init(StrBuf *sb, size_t initial_cap) {
    sb->data = (char *)malloc(initial_cap);
    check(sb->data != NULL, "Out of memory allocating string buffer");
    sb->len = 0;
    sb->cap = initial_cap;
    sb->data[0] = '\0';
}

static void sb_reserve(StrBuf *sb, size_t extra) {
    if (sb->len + extra + 1 <= sb->cap) {
        return;
    }
    size_t new_cap = sb->cap;
    while (new_cap < sb->len + extra + 1) {
        new_cap *= 2;
    }
    char *p = (char *)realloc(sb->data, new_cap);
    check(p != NULL, "Out of memory growing string buffer");
    sb->data = p;
    sb->cap = new_cap;
}

static void sb_puts(StrBuf *sb, const char *s) {
    size_t n = strlen(s);
    sb_reserve(sb, n);
    memcpy(sb->data + sb->len, s, n + 1);
    sb->len += n;
}

static void sb_put_i64(StrBuf *sb, int64_t x) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%" PRId64, x);
    check(n > 0 && (size_t)n < sizeof(tmp), "int64 format overflow");
    sb_puts(sb, tmp);
}

static void fmt_i128(i128 val, char out[64]) {
    char rev[64];
    size_t idx = 0;
    bool neg = false;
    u128 mag;
    if (val < 0) {
        neg = true;
        mag = (u128)(-(val + 1)) + 1u;
    } else {
        mag = (u128)val;
    }
    if (mag == 0) {
        rev[idx++] = '0';
    } else {
        while (mag > 0) {
            rev[idx++] = (char)('0' + (int)(mag % 10u));
            mag /= 10u;
        }
    }
    size_t pos = 0;
    if (neg) {
        out[pos++] = '-';
    }
    while (idx > 0) {
        out[pos++] = rev[--idx];
    }
    out[pos] = '\0';
}

static void sb_put_i128_quoted(StrBuf *sb, i128 val) {
    char tmp[64];
    fmt_i128(val, tmp);
    sb_puts(sb, "\"");
    sb_puts(sb, tmp);
    sb_puts(sb, "\"");
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int popcount24(uint32_t x) {
    x &= 0xFFFFFFu;
    int c = 0;
    while (x != 0) {
        x &= (x - 1u);
        ++c;
    }
    return c;
}

static i128 pow_i128(i128 base, int exp) {
    i128 res = 1;
    for (int i = 0; i < exp; ++i) {
        res *= base;
    }
    return res;
}

/* ---------- Mathematical constants matching LeechUnconditionalPiDefect ---------- */

static const uint32_t PARITY_ROWS[12] = {
    0xAE3u, 0xDC6u, 0x16Fu, 0x2DEu, 0x5BCu, 0x99Bu,
    0xB36u, 0xE6Cu, 0x63Bu, 0xE95u, 0x7C9u, 0xD71u
};

static const int PERM_INV_TABLE[24] = {
    23, 22, 11, 15, 17, 9, 19, 13, 20, 5, 16, 2,
    21, 7, 18, 3, 10, 4, 14, 6, 8, 12, 1, 0
};

static const int SEXTET_TETRADS[6][4] = {
    {0, 1, 2, 3},
    {5, 6, 8, 13},
    {7, 10, 11, 18},
    {4, 15, 17, 20},
    {9, 12, 21, 23},
    {14, 16, 19, 22}
};

typedef struct {
    int8_t c[24];
} Vec24;

static int vec24_cmp(const void *a, const void *b) {
    return memcmp(((const Vec24 *)a)->c, ((const Vec24 *)b)->c, 24);
}

static bool vec24_in_sorted(const Vec24 *sorted, size_t n, const Vec24 *v) {
    return bsearch(v, sorted, n, sizeof(Vec24), vec24_cmp) != NULL;
}

static int64_t dot_i(const Vec24 *u, const Vec24 *v) {
    int64_t s = 0;
    for (int i = 0; i < 24; ++i) {
        s += (int64_t)u->c[i] * (int64_t)v->c[i];
    }
    return s;
}

static int64_t norm_sq_i(const Vec24 *v) {
    return dot_i(v, v);
}

static bool golay_bitmap_get(const uint8_t *bm, uint32_t c) {
    if (c >= (1u << 24)) {
        return false;
    }
    return ((bm[c >> 3] >> (c & 7u)) & 1u) != 0;
}

static void golay_bitmap_set(uint8_t *bm, uint32_t c) {
    bm[c >> 3] |= (uint8_t)(1u << (c & 7u));
}

static bool in_leech(const Vec24 *v, const uint8_t *golay_bm) {
    int m = ((int)v->c[0]) & 1;
    int total = 0;
    uint32_t mask = 0;
    int target_mod4 = 2 + m;
    for (int i = 0; i < 24; ++i) {
        int vi = (int)v->c[i];
        if ((vi & 1) != m) {
            return false;
        }
        total += vi;
        if ((vi & 3) == target_mod4) {
            mask |= (1u << i);
        }
    }
    if ((total & 7) != (4 * m)) {
        return false;
    }
    return golay_bitmap_get(golay_bm, mask);
}

static Vec24 perm_shift_vec(const Vec24 *v) {
    Vec24 out;
    out.c[0] = v->c[22];
    for (int i = 1; i < 23; ++i) {
        out.c[i] = v->c[i - 1];
    }
    out.c[23] = v->c[23];
    return out;
}

static Vec24 perm_inv_vec(const Vec24 *v) {
    Vec24 out;
    for (int i = 0; i < 24; ++i) {
        out.c[i] = v->c[PERM_INV_TABLE[i]];
    }
    return out;
}

static Vec24 sign_vec(uint32_t mask, const Vec24 *v) {
    Vec24 out;
    for (int i = 0; i < 24; ++i) {
        out.c[i] = ((mask >> i) & 1u) ? (int8_t)(-v->c[i]) : v->c[i];
    }
    return out;
}

static Vec24 zeta_vec(const Vec24 *v, const int tet_of[24]) {
    int half_sums[6];
    for (int b = 0; b < 6; ++b) {
        int s = (int)v->c[SEXTET_TETRADS[b][0]] +
                (int)v->c[SEXTET_TETRADS[b][1]] +
                (int)v->c[SEXTET_TETRADS[b][2]] +
                (int)v->c[SEXTET_TETRADS[b][3]];
        check((s & 1) == 0, "Tetrad sum must be even for Leech vectors");
        half_sums[b] = s / 2;
    }
    Vec24 out;
    for (int i = 0; i < 24; ++i) {
        int b = tet_of[i];
        int val = (int)v->c[i] - half_sums[b];
        if (b == 0) {
            val = -val;
        }
        check(val >= -128 && val <= 127, "zeta_vec int8 range overflow");
        out.c[i] = (int8_t)val;
    }
    return out;
}

static int perm_shift_coord(int i) {
    if (i < 22) {
        return i + 1;
    }
    if (i == 22) {
        return 0;
    }
    return 23;
}

static uint32_t perm_shift_bits(uint32_t mask) {
    uint32_t out = 0;
    for (int i = 0; i < 24; ++i) {
        if ((mask >> i) & 1u) {
            out |= (1u << perm_shift_coord(i));
        }
    }
    return out;
}

static uint32_t perm_inv_bits(uint32_t mask) {
    uint32_t out = 0;
    for (int i = 0; i < 24; ++i) {
        if ((mask >> i) & 1u) {
            out |= (1u << PERM_INV_TABLE[i]);
        }
    }
    return out;
}

static i128 cert_even_g(i128 a, i128 b_sq) {
    i128 a2 = a * a;
    i128 a3 = a2 * a;
    i128 a4 = a3 * a;
    i128 b2 = b_sq * b_sq;
    i128 b3 = b2 * b_sq;
    return (i128)560 * a4 - (i128)232 * a3 * b_sq + (i128)27 * a2 * b2 - a * b3;
}

static i128 cert_poly_expanded(i128 a, i128 b) {
    i128 a2 = a * a;
    i128 a5 = a2 * a2 * a;
    i128 a7 = a5 * a2;
    i128 a9 = a7 * a2;
    i128 b2 = b * b;
    i128 b4 = b2 * b2;
    return ((i128)800 * a9 - (i128)272 * a7 * b2 + (i128)18 * a5 * b4) + b * cert_even_g(a2, b2);
}

static void check_generator_on_basis(
    const Vec24 basis37[37],
    const Vec24 imgs[37],
    const uint8_t *golay_bm,
    const char *name
) {
    for (int i = 0; i < 37; ++i) {
        check(in_leech(&imgs[i], golay_bm), name);
    }
    for (int i = 0; i < 37; ++i) {
        for (int j = i; j < 37; ++j) {
            check(dot_i(&imgs[i], &imgs[j]) == dot_i(&basis37[i], &basis37[j]), name);
        }
    }
}

typedef struct {
    const char *label;
    int8_t w[24];
} EvenDir;

typedef struct {
    const char *label;
    int8_t w[24];
    int64_t b_val;
} PolyDir;

typedef struct {
    int k;
    uint64_t num;
    uint64_t denom;
    bool exact_match;
    i128 sum_2k;
    i128 lhs;
    i128 rhs;
} MomentRow;

typedef struct {
    const char *label;
    int64_t norm_sq;
    int64_t B;
    i128 sum_g;
    i128 scaled_lhs;
    i128 scaled_rhs;
} EvenCaseOut;

typedef struct {
    const char *label;
    int64_t norm_sq;
    int64_t b;
    i128 sum_cert;
    i128 lhs;
    i128 rhs;
} PolyCaseOut;

int main(int argc, char **argv) {
    bool digest_only = false;
    if (argc == 2 && strcmp(argv[1], "--digest-only") == 0) {
        digest_only = true;
    } else if (argc == 2 && strcmp(argv[1], "--check") == 0) {
        digest_only = false;
    } else if (argc != 1) {
        fprintf(stderr, "Usage: verify_leech_unconditional [--check | --digest-only]\n");
        return 2;
    }

    /* 1. Extended binary Golay code G_24 */
    uint32_t rows[12];
    for (int k = 0; k < 12; ++k) {
        rows[k] = ((PARITY_ROWS[k] & 0xFFFu) << 12) | (1u << k);
    }
    for (int i = 0; i < 12; ++i) {
        check((popcount24(rows[i]) % 4) == 0, "Golay generator row not doubly-even");
        for (int j = 0; j < 12; ++j) {
            check((popcount24(rows[i] & rows[j]) % 2) == 0, "Golay generator rows not orthogonal");
        }
    }

    uint8_t *golay_bm = (uint8_t *)calloc(1u << 21, 1);
    check(golay_bm != NULL, "Out of memory allocating Golay bitmap");

    uint32_t codewords[GOLAY_SIZE];
    uint32_t octads[OCTAD_SIZE];
    size_t octad_count = 0;
    int weight_counts[25];
    memset(weight_counts, 0, sizeof(weight_counts));
    int oct_00 = 0, oct_01 = 0, oct_10 = 0, oct_11 = 0;
    size_t unique_cw = 0;

    for (uint32_t x = 0; x < GOLAY_SIZE; ++x) {
        uint32_t p = 0;
        for (int k = 0; k < 12; ++k) {
            if ((x >> k) & 1u) {
                p ^= PARITY_ROWS[k];
            }
        }
        uint32_t c = (p << 12) | x;
        codewords[x] = c;
        if (!golay_bitmap_get(golay_bm, c)) {
            golay_bitmap_set(golay_bm, c);
            ++unique_cw;
        }
        int w = popcount24(c);
        weight_counts[w]++;
        if (w == 8) {
            check(octad_count < OCTAD_SIZE, "Too many octads");
            octads[octad_count++] = c;
            int b0 = (int)(c & 1u);
            int b1 = (int)((c >> 1) & 1u);
            if (b0 == 0 && b1 == 0) ++oct_00;
            else if (b0 == 0 && b1 == 1) ++oct_01;
            else if (b0 == 1 && b1 == 0) ++oct_10;
            else ++oct_11;
        }
    }

    check(unique_cw == GOLAY_SIZE, "Golay code must have 4096 distinct codewords");
    for (int k = 0; k < 12; ++k) {
        check(golay_bitmap_get(golay_bm, rows[k]), "Generator row missing from Golay code");
    }
    for (int w = 0; w <= 24; ++w) {
        int exp_w = 0;
        if (w == 0 || w == 24) exp_w = 1;
        else if (w == 8 || w == 16) exp_w = 759;
        else if (w == 12) exp_w = 2576;
        check(weight_counts[w] == exp_w, "Golay weight enumerator mismatch");
    }
    check(octad_count == OCTAD_SIZE, "Octad count != 759");
    check(oct_00 == 330 && oct_01 == 176 && oct_10 == 176 && oct_11 == 77,
          "Octad (bit0, bit1) counts mismatch");

    /* 2. Full 196,560-vector Leech minimal shell */
    Vec24 *shell = (Vec24 *)malloc(SHELL_SIZE * sizeof(Vec24));
    Vec24 *shell_sorted = (Vec24 *)malloc(SHELL_SIZE * sizeof(Vec24));
    check(shell != NULL && shell_sorted != NULL, "Out of memory allocating Leech shell");

    size_t idx = 0;
    /* Shape A: 276 * 4 = 1104 */
    size_t start_a = idx;
    for (int i = 0; i < 24; ++i) {
        for (int j = i + 1; j < 24; ++j) {
            static const int8_t signs[2] = {4, -4};
            for (int si = 0; si < 2; ++si) {
                for (int sj = 0; sj < 2; ++sj) {
                    Vec24 v;
                    memset(&v, 0, sizeof(v));
                    v.c[i] = signs[si];
                    v.c[j] = signs[sj];
                    shell[idx++] = v;
                }
            }
        }
    }
    size_t count_a = idx - start_a;

    /* Shape B: 759 * 128 = 97152 */
    size_t start_b = idx;
    for (size_t oi = 0; oi < octad_count; ++oi) {
        uint32_t c = octads[oi];
        int pos[8];
        int pcnt = 0;
        for (int i = 0; i < 24; ++i) {
            if ((c >> i) & 1u) {
                pos[pcnt++] = i;
            }
        }
        check(pcnt == 8, "Octad weight != 8");
        for (uint32_t s = 0; s < 128u; ++s) {
            Vec24 v;
            memset(&v, 0, sizeof(v));
            int par = 0;
            for (int r = 0; r < 7; ++r) {
                if ((s >> r) & 1u) {
                    v.c[pos[r]] = -2;
                    par ^= 1;
                } else {
                    v.c[pos[r]] = 2;
                }
            }
            v.c[pos[7]] = par ? -2 : 2;
            shell[idx++] = v;
        }
    }
    size_t count_b = idx - start_b;

    /* Shape C: 24 * 4096 = 98304 */
    size_t start_c = idx;
    for (int k = 0; k < 24; ++k) {
        for (uint32_t ci = 0; ci < GOLAY_SIZE; ++ci) {
            uint32_t c = codewords[ci];
            Vec24 v;
            for (int i = 0; i < 24; ++i) {
                v.c[i] = ((c >> i) & 1u) ? -1 : 1;
            }
            v.c[k] = ((c >> k) & 1u) ? 3 : -3;
            shell[idx++] = v;
        }
    }
    size_t count_c = idx - start_c;

    check(count_a == 1104u && count_b == 97152u && count_c == 98304u && idx == SHELL_SIZE,
          "Leech shell shape counts mismatch");

    memcpy(shell_sorted, shell, SHELL_SIZE * sizeof(Vec24));
    qsort(shell_sorted, SHELL_SIZE, sizeof(Vec24), vec24_cmp);
    for (size_t i = 1; i < SHELL_SIZE; ++i) {
        check(vec24_cmp(&shell_sorted[i - 1], &shell_sorted[i]) < 0,
              "Minimal shell vectors are not pairwise distinct");
    }

    for (size_t i = 0; i < SHELL_SIZE; ++i) {
        check(in_leech(&shell[i], golay_bm), "Shell vector failed InLeech");
        check(norm_sq_i(&shell[i]) == 32, "Shell vector norm^2 != 32");
        Vec24 neg_v;
        for (int j = 0; j < 24; ++j) {
            neg_v.c[j] = (int8_t)(-shell[i].c[j]);
        }
        check(vec24_in_sorted(shell_sorted, SHELL_SIZE, &neg_v), "Minimal shell is not antipodal");
    }

    /* 3. Exact u0 = (4, 4, 0^22) histogram and Sidelnikov moments k = 1..6 */
    int64_t hist_m32 = 0, hist_m16 = 0, hist_m8 = 0, hist_0 = 0;
    int64_t hist_p8 = 0, hist_p16 = 0, hist_p32 = 0;
    for (size_t i = 0; i < SHELL_SIZE; ++i) {
        int d = 4 * (int)shell[i].c[0] + 4 * (int)shell[i].c[1];
        if (d == -32) ++hist_m32;
        else if (d == -16) ++hist_m16;
        else if (d == -8) ++hist_m8;
        else if (d == 0) ++hist_0;
        else if (d == 8) ++hist_p8;
        else if (d == 16) ++hist_p16;
        else if (d == 32) ++hist_p32;
        else fail("Unexpected dot product with u0");
    }
    check(hist_m32 == 1 && hist_m16 == 4600 && hist_m8 == 47104 && hist_0 == 93150 &&
          hist_p8 == 47104 && hist_p16 == 4600 && hist_p32 == 1,
          "u0 dot histogram mismatch");

    const int64_t hist_vals[7] = {-32, -16, -8, 0, 8, 16, 32};
    const int64_t hist_cnts[7] = {hist_m32, hist_m16, hist_m8, hist_0, hist_p8, hist_p16, hist_p32};

    for (int m = 0; m < 6; ++m) {
        int p = 2 * m + 1;
        i128 s_odd = 0;
        for (int t = 0; t < 7; ++t) {
            s_odd += (i128)hist_cnts[t] * pow_i128((i128)hist_vals[t], p);
        }
        check(s_odd == 0, "Odd Sidelnikov moment failed to vanish");
    }

    MomentRow moment_rows[6];
    uint64_t double_fact = 1;
    uint64_t rising_den = 1;
    for (int k = 1; k <= 6; ++k) {
        double_fact *= (uint64_t)(2 * k - 1);
        rising_den *= (uint64_t)(24 + 2 * (k - 1));
        uint64_t g = gcd_u64(double_fact, rising_den);
        uint64_t num_k = double_fact / g;
        uint64_t den_k = rising_den / g;
        i128 s_2k = 0;
        for (int t = 0; t < 7; ++t) {
            s_2k += (i128)hist_cnts[t] * pow_i128((i128)hist_vals[t], 2 * k);
        }
        i128 lhs_k = (i128)den_k * s_2k;
        i128 rhs_k = (i128)num_k * (i128)SHELL_SIZE * pow_i128((i128)32, 2 * k);
        bool exact_match = (lhs_k == rhs_k);
        if (k <= 5) {
            check(exact_match, "Sidelnikov even moment k<=5 mismatch");
        } else {
            check(!exact_match, "Sidelnikov k=6 sharpness failed");
        }
        moment_rows[k - 1].k = k;
        moment_rows[k - 1].num = num_k;
        moment_rows[k - 1].denom = den_k;
        moment_rows[k - 1].exact_match = exact_match;
        moment_rows[k - 1].sum_2k = s_2k;
        moment_rows[k - 1].lhs = lhs_k;
        moment_rows[k - 1].rhs = rhs_k;
    }

    /* 4. Co_0 generator preservation (37 basis vectors + full shell) & M_24 transitivity orbits */
    Vec24 basis37[37];
    memset(basis37, 0, sizeof(basis37));
    basis37[0].c[0] = -3;
    for (int i = 1; i < 24; ++i) basis37[0].c[i] = 1;
    for (int k = 0; k < 12; ++k) {
        for (int i = 0; i < 24; ++i) {
            basis37[1 + k].c[i] = ((rows[k] >> i) & 1u) ? 2 : 0;
        }
    }
    for (int j = 1; j < 24; ++j) {
        basis37[12 + j].c[0] = 4;
        basis37[12 + j].c[j] = -4;
    }
    basis37[36].c[0] = 8;

    for (int i = 0; i < 37; ++i) {
        check(in_leech(&basis37[i], golay_bm), "Leech basis vector failed InLeech");
    }

    int tet_of[24];
    bool seen_coord[24];
    memset(seen_coord, 0, sizeof(seen_coord));
    for (int b = 0; b < 6; ++b) {
        for (int r = 0; r < 4; ++r) {
            int cidx = SEXTET_TETRADS[b][r];
            check(cidx >= 0 && cidx < 24 && !seen_coord[cidx], "Invalid sextet partition");
            seen_coord[cidx] = true;
            tet_of[cidx] = b;
        }
    }
    for (int i = 0; i < 24; ++i) {
        check(seen_coord[i], "Sextet does not cover all 24 coordinates");
        check(PERM_INV_TABLE[PERM_INV_TABLE[i]] == i, "permInvTable is not an involution");
    }

    Vec24 imgs[37];
    for (int i = 0; i < 37; ++i) imgs[i] = perm_shift_vec(&basis37[i]);
    check_generator_on_basis(basis37, imgs, golay_bm, "permShift failed basis37");

    for (int i = 0; i < 37; ++i) imgs[i] = perm_inv_vec(&basis37[i]);
    check_generator_on_basis(basis37, imgs, golay_bm, "permInv failed basis37");

    for (int i = 0; i < 37; ++i) imgs[i] = zeta_vec(&basis37[i], tet_of);
    check_generator_on_basis(basis37, imgs, golay_bm, "zeta failed basis37");
    for (int i = 0; i < 37; ++i) {
        Vec24 z2 = zeta_vec(&imgs[i], tet_of);
        check(vec24_cmp(&z2, &basis37[i]) == 0, "zeta not involution on basis37");
    }

    uint32_t sign_masks[13];
    for (int k = 0; k < 12; ++k) sign_masks[k] = rows[k];
    sign_masks[12] = 0xFFFFFFu;
    for (int s = 0; s < 13; ++s) {
        for (int i = 0; i < 37; ++i) imgs[i] = sign_vec(sign_masks[s], &basis37[i]);
        check_generator_on_basis(basis37, imgs, golay_bm, "sign generator failed basis37");
    }

    for (size_t i = 0; i < SHELL_SIZE; ++i) {
        Vec24 v_sh = perm_shift_vec(&shell[i]);
        Vec24 v_in = perm_inv_vec(&shell[i]);
        Vec24 v_sg = sign_vec(rows[0], &shell[i]);
        Vec24 v_ze = zeta_vec(&shell[i], tet_of);
        Vec24 v_z2 = zeta_vec(&v_ze, tet_of);
        check(vec24_in_sorted(shell_sorted, SHELL_SIZE, &v_sh), "permShift left minimal shell");
        check(vec24_in_sorted(shell_sorted, SHELL_SIZE, &v_in), "permInv left minimal shell");
        check(vec24_in_sorted(shell_sorted, SHELL_SIZE, &v_sg), "sign(row0) left minimal shell");
        check(vec24_in_sorted(shell_sorted, SHELL_SIZE, &v_ze), "zeta left minimal shell");
        check(vec24_cmp(&v_z2, &shell[i]) == 0, "zeta not involution on minimal shell");
    }

    /* M_24 orbits: coordinates (24), unordered pairs (276), octads (759) */
    bool c_vis[24];
    memset(c_vis, 0, sizeof(c_vis));
    int c_q[24], c_head = 0, c_tail = 0;
    c_vis[0] = true;
    c_q[c_tail++] = 0;
    while (c_head < c_tail) {
        int cur = c_q[c_head++];
        int nxts[2] = {perm_shift_coord(cur), PERM_INV_TABLE[cur]};
        for (int t = 0; t < 2; ++t) {
            if (!c_vis[nxts[t]]) {
                c_vis[nxts[t]] = true;
                c_q[c_tail++] = nxts[t];
            }
        }
    }
    int c_orb = c_tail;

    bool p_vis[24][24];
    memset(p_vis, 0, sizeof(p_vis));
    int pq_a[300], pq_b[300], p_head = 0, p_tail = 0;
    p_vis[0][1] = true;
    pq_a[p_tail] = 0;
    pq_b[p_tail] = 1;
    ++p_tail;
    while (p_head < p_tail) {
        int a = pq_a[p_head];
        int b = pq_b[p_head];
        ++p_head;
        int cand[2][2] = {
            {perm_shift_coord(a), perm_shift_coord(b)},
            {PERM_INV_TABLE[a], PERM_INV_TABLE[b]}
        };
        for (int t = 0; t < 2; ++t) {
            int na = cand[t][0], nb = cand[t][1];
            if (na > nb) {
                int tmp = na;
                na = nb;
                nb = tmp;
            }
            if (!p_vis[na][nb]) {
                p_vis[na][nb] = true;
                pq_a[p_tail] = na;
                pq_b[p_tail] = nb;
                ++p_tail;
            }
        }
    }
    int p_orb = p_tail;

    uint8_t *oct_vis = (uint8_t *)calloc(1u << 21, 1);
    check(oct_vis != NULL, "Out of memory allocating octad BFS bitmap");
    uint32_t oq[OCTAD_SIZE + 8];
    size_t o_head = 0, o_tail = 0;
    golay_bitmap_set(oct_vis, rows[0]);
    oq[o_tail++] = rows[0];
    while (o_head < o_tail) {
        uint32_t cur = oq[o_head++];
        uint32_t nxts[2] = {perm_shift_bits(cur), perm_inv_bits(cur)};
        for (int t = 0; t < 2; ++t) {
            uint32_t nxt = nxts[t];
            if (!golay_bitmap_get(oct_vis, nxt)) {
                check(golay_bitmap_get(golay_bm, nxt) && popcount24(nxt) == 8,
                      "M_24 generator mapped octad outside G_24 octads");
                check(o_tail < OCTAD_SIZE, "M_24 octad orbit exceeded 759");
                golay_bitmap_set(oct_vis, nxt);
                oq[o_tail++] = nxt;
            }
        }
    }
    int o_orb = (int)o_tail;
    free(oct_vis);
    check(c_orb == 24 && p_orb == 276 && o_orb == 759, "M_24 orbit sizes mismatch");

    /* 5. Degree-8 certEvenG & degree-9 certPolyExpanded full-shell checks */
    const EvenDir even_dirs[4] = {
        {"deep_hole_4_0x23", {4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}},
        {"type3_5_1x23",     {5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1}},
        {"u0_4_4_0x22",      {4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}},
        {"w_2_1x4_0x19",     {2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}}
    };
    EvenCaseOut even_out[4];
    for (int d_idx = 0; d_idx < 4; ++d_idx) {
        Vec24 w;
        memcpy(w.c, even_dirs[d_idx].w, 24);
        int64_t nw = norm_sq_i(&w);
        int64_t b_sq = 32 * nw;
        i128 total_g = 0;
        for (size_t i = 0; i < SHELL_SIZE; ++i) {
            int64_t dp = dot_i(&w, &shell[i]);
            total_g += cert_even_g((i128)dp * (i128)dp, (i128)b_sq);
        }
        i128 lhs = (i128)524160 * total_g;
        i128 rhs = (i128)600 * (i128)SHELL_SIZE * pow_i128((i128)b_sq, 4);
        check(lhs == rhs, "certEvenG full-shell sum mismatch");
        even_out[d_idx].label = even_dirs[d_idx].label;
        even_out[d_idx].norm_sq = nw;
        even_out[d_idx].B = b_sq;
        even_out[d_idx].sum_g = total_g;
        even_out[d_idx].scaled_lhs = lhs;
        even_out[d_idx].scaled_rhs = rhs;
    }

    const PolyDir poly_dirs[5] = {
        {"u0_4_4_0x22",  {4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}, 32},
        {"w_1_1_0x22",   {1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}, 8},
        {"w_1x8_0x16",   {1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}, 16},
        {"w_2_1x4_0x19", {2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}, 16},
        {"w_3_1x9_0x14", {3,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0}, 24}
    };
    PolyCaseOut poly_out[5];
    for (int d_idx = 0; d_idx < 5; ++d_idx) {
        Vec24 w;
        memcpy(w.c, poly_dirs[d_idx].w, 24);
        int64_t nw = norm_sq_i(&w);
        int64_t b_val = poly_dirs[d_idx].b_val;
        check(b_val * b_val == 32 * nw, "b^2 != 32*normSq for certPolyExpanded");
        i128 total_cert = 0;
        for (size_t i = 0; i < SHELL_SIZE; ++i) {
            int64_t dp = dot_i(&w, &shell[i]);
            total_cert += cert_poly_expanded((i128)dp, (i128)b_val);
        }
        i128 lhs = (i128)1118208 * total_cert;
        i128 rhs = (i128)SHELL_SIZE * pow_i128((i128)b_val, 9) * (i128)1280;
        check(lhs == rhs, "certPolyExpanded full-shell sum mismatch");
        poly_out[d_idx].label = poly_dirs[d_idx].label;
        poly_out[d_idx].norm_sq = nw;
        poly_out[d_idx].b = b_val;
        poly_out[d_idx].sum_cert = total_cert;
        poly_out[d_idx].lhs = lhs;
        poly_out[d_idx].rhs = rhs;
    }

    /* 6. Exact full-shell polar witnesses & 24x24 integral Cramer certificates */
    Vec24 w_deep, w_type3;
    memset(&w_deep, 0, sizeof(w_deep));
    w_deep.c[0] = 4;
    w_type3.c[0] = 5;
    for (int i = 1; i < 24; ++i) w_type3.c[i] = 1;

    int64_t max_abs_deep = 0, hits_deep_pos = 0;
    int64_t max_abs_type3 = 0, hits_type3_pos = 0;
    for (size_t i = 0; i < SHELL_SIZE; ++i) {
        int64_t dd = dot_i(&w_deep, &shell[i]);
        int64_t ad = dd < 0 ? -dd : dd;
        if (ad > max_abs_deep) max_abs_deep = ad;
        if (dd == 16) ++hits_deep_pos;

        int64_t dt = dot_i(&w_type3, &shell[i]);
        int64_t at = dt < 0 ? -dt : dt;
        if (at > max_abs_type3) max_abs_type3 = at;
        if (dt == 24) ++hits_type3_pos;
    }
    check(max_abs_deep == 16 && hits_deep_pos == 46, "Deep-hole polar bounds mismatch");
    check(max_abs_type3 == 24 && hits_type3_pos == 552, "Type-3 polar bounds mismatch");

    uint64_t qd_num = (uint64_t)norm_sq_i(&w_deep);
    uint64_t qd_den = 16u * 16u;
    uint64_t gd = gcd_u64(qd_num, qd_den);
    qd_num /= gd; qd_den /= gd;

    uint64_t qt_num = (uint64_t)norm_sq_i(&w_type3);
    uint64_t qt_den = 24u * 24u;
    uint64_t gt = gcd_u64(qt_num, qt_den);
    qt_num /= gt; qt_den /= gt;

    check(qd_num == 1 && qd_den == 16, "qDeepHole norm^2 != 1/16");
    check(qt_num == 1 && qt_den == 12, "qType3 norm^2 != 1/12");

    uint64_t td_num = qd_den, td_den = 8u * qd_num;
    uint64_t gtd = gcd_u64(td_num, td_den);
    td_num /= gtd; td_den /= gtd;

    uint64_t tt_num = qt_den, tt_den = 8u * qt_num;
    uint64_t gtt = gcd_u64(tt_num, tt_den);
    tt_num /= gtt; tt_den /= gtt;

    check(td_num == 2 && td_den == 1, "4*cos^2(theta_deep) != 2");
    check(tt_num == 3 && tt_den == 2, "4*cos^2(theta_type3) != 3/2");

    /* Cramer deep hole: B_deep * A_deep = 8*I */
    Vec24 a_deep[24];
    int64_t b_deep[24][24];
    memset(a_deep, 0, sizeof(a_deep));
    memset(b_deep, 0, sizeof(b_deep));
    for (int k = 0; k < 24; ++k) {
        a_deep[k].c[0] = 4;
        if (k == 0) a_deep[k].c[1] = 4;
        else if (k == 1) a_deep[k].c[1] = -4;
        else a_deep[k].c[k] = 4;
        check(vec24_in_sorted(shell_sorted, SHELL_SIZE, &a_deep[k]), "A_deep row not in shell");
    }
    for (int i = 0; i < 24; ++i) {
        for (int k = 0; k < 24; ++k) {
            if (i == 0) b_deep[i][k] = (k == 0 || k == 1) ? 1 : 0;
            else if (i == 1) b_deep[i][k] = (k == 0) ? 1 : ((k == 1) ? -1 : 0);
            else b_deep[i][k] = (k == 0 || k == 1) ? -1 : ((k == i) ? 2 : 0);
        }
    }
    for (int i = 0; i < 24; ++i) {
        for (int j = 0; j < 24; ++j) {
            int64_t s = 0;
            for (int k = 0; k < 24; ++k) {
                s += b_deep[i][k] * (int64_t)a_deep[k].c[j];
            }
            check(s == (i == j ? 8 : 0), "B_deep * A_deep != 8*I");
        }
    }
    int64_t b_deep_ones[24];
    for (int i = 0; i < 24; ++i) {
        int64_t s = 0;
        for (int k = 0; k < 24; ++k) s += b_deep[i][k];
        b_deep_ones[i] = s;
    }
    check(b_deep_ones[0] == 2, "B_deep * 1 coord 0 != 2");
    for (int i = 1; i < 24; ++i) check(b_deep_ones[i] == 0, "B_deep * 1 coord >0 != 0");
    for (int k = 0; k < 24; ++k) {
        int64_t s = 0;
        for (int i = 0; i < 24; ++i) s += b_deep_ones[i] * (int64_t)a_deep[k].c[i];
        check(s == 8, "A_deep * (B_deep*1) != 8");
    }

    /* Cramer Type-3: B_type3 * A_type3 = 24*I */
    Vec24 a_type3[24];
    int64_t b_type3[24][24];
    memset(a_type3, 0, sizeof(a_type3));
    memset(b_type3, 0, sizeof(b_type3));
    for (int i = 0; i < 24; ++i) {
        a_type3[0].c[i] = ((rows[0] >> i) & 1u) ? -1 : 1;
    }
    a_type3[0].c[0] = (rows[0] & 1u) ? 3 : -3;
    for (int k = 1; k < 24; ++k) {
        a_type3[k].c[0] = 4;
        a_type3[k].c[k] = 4;
    }
    for (int k = 0; k < 24; ++k) {
        check(vec24_in_sorted(shell_sorted, SHELL_SIZE, &a_type3[k]), "A_type3 row not in shell");
    }
    int64_t b0[24];
    b0[0] = -4;
    for (int j = 1; j < 24; ++j) {
        b0[j] = ((rows[0] >> j) & 1u) ? -1 : 1;
    }
    for (int i = 0; i < 24; ++i) {
        for (int k = 0; k < 24; ++k) {
            if (i == 0) b_type3[i][k] = b0[k];
            else b_type3[i][k] = (k == i ? 6 : 0) - b0[k];
        }
    }
    for (int i = 0; i < 24; ++i) {
        for (int j = 0; j < 24; ++j) {
            int64_t s = 0;
            for (int k = 0; k < 24; ++k) {
                s += b_type3[i][k] * (int64_t)a_type3[k].c[j];
            }
            check(s == (i == j ? 24 : 0), "B_type3 * A_type3 != 24*I");
        }
    }
    int64_t b_type3_ones[24];
    for (int i = 0; i < 24; ++i) {
        int64_t s = 0;
        for (int k = 0; k < 24; ++k) s += b_type3[i][k];
        b_type3_ones[i] = s;
    }
    check(b_type3_ones[0] == 5, "B_type3 * 1 coord 0 != 5");
    for (int i = 1; i < 24; ++i) check(b_type3_ones[i] == 1, "B_type3 * 1 coord >0 != 1");
    for (int k = 0; k < 24; ++k) {
        int64_t s = 0;
        for (int i = 0; i < 24; ++i) s += b_type3_ones[i] * (int64_t)a_type3[k].c[i];
        check(s == 24, "A_type3 * (B_type3*1) != 24");
    }

    /* ---------- Emit canonical sorted-key JSON payload ---------- */
    StrBuf sb;
    sb_init(&sb, 8192);

    sb_puts(&sb, "{\"cert_even_g\":{\"cases\":[");
    for (int i = 0; i < 4; ++i) {
        if (i > 0) sb_puts(&sb, ",");
        sb_puts(&sb, "{\"B\":");
        sb_put_i64(&sb, even_out[i].B);
        sb_puts(&sb, ",\"norm_sq\":");
        sb_put_i64(&sb, even_out[i].norm_sq);
        sb_puts(&sb, ",\"scaled_lhs\":");
        sb_put_i128_quoted(&sb, even_out[i].scaled_lhs);
        sb_puts(&sb, ",\"scaled_rhs\":");
        sb_put_i128_quoted(&sb, even_out[i].scaled_rhs);
        sb_puts(&sb, ",\"sum_g\":");
        sb_put_i128_quoted(&sb, even_out[i].sum_g);
        sb_puts(&sb, ",\"w_label\":\"");
        sb_puts(&sb, even_out[i].label);
        sb_puts(&sb, "\"}");
    }
    sb_puts(&sb, "],\"denom\":524160,\"num\":600},\"cert_poly_expanded\":{\"cases\":[");
    for (int i = 0; i < 5; ++i) {
        if (i > 0) sb_puts(&sb, ",");
        sb_puts(&sb, "{\"b\":");
        sb_put_i64(&sb, poly_out[i].b);
        sb_puts(&sb, ",\"lhs\":");
        sb_put_i128_quoted(&sb, poly_out[i].lhs);
        sb_puts(&sb, ",\"norm_sq\":");
        sb_put_i64(&sb, poly_out[i].norm_sq);
        sb_puts(&sb, ",\"rhs\":");
        sb_put_i128_quoted(&sb, poly_out[i].rhs);
        sb_puts(&sb, ",\"sum_cert\":");
        sb_put_i128_quoted(&sb, poly_out[i].sum_cert);
        sb_puts(&sb, ",\"w_label\":\"");
        sb_puts(&sb, poly_out[i].label);
        sb_puts(&sb, "\"}");
    }
    sb_puts(&sb, "],\"expectation_scaled\":1280,\"moment_l\":1118208},\"co0_transitivity\":{");
    sb_puts(&sb, "\"generators_preserve_basis_37\":true,\"generators_preserve_dot_basis_37\":true,");
    sb_puts(&sb, "\"generators_preserve_shell_196560\":true,\"m24_coord_orbit\":");
    sb_put_i64(&sb, c_orb);
    sb_puts(&sb, ",\"m24_octad_orbit\":");
    sb_put_i64(&sb, o_orb);
    sb_puts(&sb, ",\"m24_pair_orbit\":");
    sb_put_i64(&sb, p_orb);
    sb_puts(&sb, ",\"sign_gens_checked\":13,\"zeta_involution_shell_verified\":true},");

    sb_puts(&sb, "\"cramer_certificates\":{\"deep_hole\":{\"all_rows_in_shell\":true,\"b_mul_a_diag\":8,");
    sb_puts(&sb, "\"b_mul_ones_coord0\":");
    sb_put_i64(&sb, b_deep_ones[0]);
    sb_puts(&sb, ",\"b_mul_ones_other\":");
    sb_put_i64(&sb, b_deep_ones[1]);
    sb_puts(&sb, ",\"four_cos_sq_den\":");
    sb_put_i64(&sb, (int64_t)td_den);
    sb_puts(&sb, ",\"four_cos_sq_num\":");
    sb_put_i64(&sb, (int64_t)td_num);
    sb_puts(&sb, ",\"max_abs_dot_shell\":");
    sb_put_i64(&sb, max_abs_deep);
    sb_puts(&sb, ",\"norm_sq_den\":");
    sb_put_i64(&sb, (int64_t)qd_den);
    sb_puts(&sb, ",\"norm_sq_num\":");
    sb_put_i64(&sb, (int64_t)qd_num);
    sb_puts(&sb, ",\"tight_shell_hits_pos\":");
    sb_put_i64(&sb, hits_deep_pos);

    sb_puts(&sb, "},\"type3\":{\"all_rows_in_shell\":true,\"b_mul_a_diag\":24,\"b_mul_ones_coord0\":");
    sb_put_i64(&sb, b_type3_ones[0]);
    sb_puts(&sb, ",\"b_mul_ones_other\":");
    sb_put_i64(&sb, b_type3_ones[1]);
    sb_puts(&sb, ",\"four_cos_sq_den\":");
    sb_put_i64(&sb, (int64_t)tt_den);
    sb_puts(&sb, ",\"four_cos_sq_num\":");
    sb_put_i64(&sb, (int64_t)tt_num);
    sb_puts(&sb, ",\"max_abs_dot_shell\":");
    sb_put_i64(&sb, max_abs_type3);
    sb_puts(&sb, ",\"norm_sq_den\":");
    sb_put_i64(&sb, (int64_t)qt_den);
    sb_puts(&sb, ",\"norm_sq_num\":");
    sb_put_i64(&sb, (int64_t)qt_num);
    sb_puts(&sb, ",\"tight_shell_hits_pos\":");
    sb_put_i64(&sb, hits_type3_pos);
    sb_puts(&sb, "}},");

    sb_puts(&sb, "\"golay_g24\":{\"codeword_count\":4096,\"octad_bit01_counts\":{\"00\":");
    sb_put_i64(&sb, oct_00);
    sb_puts(&sb, ",\"01\":");
    sb_put_i64(&sb, oct_01);
    sb_puts(&sb, ",\"10\":");
    sb_put_i64(&sb, oct_10);
    sb_puts(&sb, ",\"11\":");
    sb_put_i64(&sb, oct_11);
    sb_puts(&sb, "},\"self_orthogonal_12x12\":true,\"weights\":{\"0\":");
    sb_put_i64(&sb, weight_counts[0]);
    sb_puts(&sb, ",\"12\":");
    sb_put_i64(&sb, weight_counts[12]);
    sb_puts(&sb, ",\"16\":");
    sb_put_i64(&sb, weight_counts[16]);
    sb_puts(&sb, ",\"24\":");
    sb_put_i64(&sb, weight_counts[24]);
    sb_puts(&sb, ",\"8\":");
    sb_put_i64(&sb, weight_counts[8]);
    sb_puts(&sb, "}},");

    sb_puts(&sb, "\"leech_shell\":{\"all_in_leech\":true,\"all_norm_sq_32\":true,\"all_unique\":true,");
    sb_puts(&sb, "\"antipodal\":true,\"shape_a_count\":");
    sb_put_i64(&sb, (int64_t)count_a);
    sb_puts(&sb, ",\"shape_b_count\":");
    sb_put_i64(&sb, (int64_t)count_b);
    sb_puts(&sb, ",\"shape_c_count\":");
    sb_put_i64(&sb, (int64_t)count_c);
    sb_puts(&sb, ",\"total_count\":");
    sb_put_i64(&sb, (int64_t)SHELL_SIZE);
    sb_puts(&sb, "},");

    sb_puts(&sb, "\"polar_bounds\":{\"cos_sq_deep_hole\":\"1/2\",\"cos_sq_strict_lower\":\"1/4\",");
    sb_puts(&sb, "\"cos_sq_type3\":\"3/8\",\"deep_hole_norm_sq\":\"1/16\",\"four_cos_sq_deep\":\"2/1\",");
    sb_puts(&sb, "\"four_cos_sq_strict_lower\":\"1\",\"four_cos_sq_upper_inclusive\":\"3/2\",");
    sb_puts(&sb, "\"strict_upper_norm_sq\":\"1/8\",\"type3_norm_sq\":\"1/12\"},");

    sb_puts(&sb, "\"sidelnikov_moments_u0\":{\"even_moments\":[");
    for (int i = 0; i < 6; ++i) {
        if (i > 0) sb_puts(&sb, ",");
        sb_puts(&sb, "{\"denom\":");
        sb_put_i64(&sb, (int64_t)moment_rows[i].denom);
        sb_puts(&sb, ",\"exact_match\":");
        sb_puts(&sb, moment_rows[i].exact_match ? "true" : "false");
        sb_puts(&sb, ",\"k\":");
        sb_put_i64(&sb, moment_rows[i].k);
        sb_puts(&sb, ",\"lhs\":");
        sb_put_i128_quoted(&sb, moment_rows[i].lhs);
        sb_puts(&sb, ",\"num\":");
        sb_put_i64(&sb, (int64_t)moment_rows[i].num);
        sb_puts(&sb, ",\"rhs\":");
        sb_put_i128_quoted(&sb, moment_rows[i].rhs);
        sb_puts(&sb, ",\"sum_2k\":");
        sb_put_i128_quoted(&sb, moment_rows[i].sum_2k);
        sb_puts(&sb, "}");
    }
    sb_puts(&sb, "],\"histogram\":{\"-16\":");
    sb_put_i64(&sb, hist_m16);
    sb_puts(&sb, ",\"-32\":");
    sb_put_i64(&sb, hist_m32);
    sb_puts(&sb, ",\"-8\":");
    sb_put_i64(&sb, hist_m8);
    sb_puts(&sb, ",\"0\":");
    sb_put_i64(&sb, hist_0);
    sb_puts(&sb, ",\"16\":");
    sb_put_i64(&sb, hist_p16);
    sb_puts(&sb, ",\"32\":");
    sb_put_i64(&sb, hist_p32);
    sb_puts(&sb, ",\"8\":");
    sb_put_i64(&sb, hist_p8);
    sb_puts(&sb, "},\"odd_moments_zero_1_to_11\":true}}");

    Sha256Ctx sha;
    uint8_t digest_bin[32];
    char digest_hex[65];
    sha256_init(&sha);
    sha256_update(&sha, (const uint8_t *)sb.data, sb.len);
    sha256_final(&sha, digest_bin);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 32; ++i) {
        digest_hex[2 * i] = HEX[(digest_bin[i] >> 4) & 0xFu];
        digest_hex[2 * i + 1] = HEX[digest_bin[i] & 0xFu];
    }
    digest_hex[64] = '\0';

    if (digest_only) {
        printf("%s\n", digest_hex);
    } else {
        printf("{\"payload\":%s,\"payload_sha256\":\"%s\",\"status\":\"PASS\"}\n",
               sb.data, digest_hex);
    }

    free(sb.data);
    free(shell_sorted);
    free(shell);
    free(golay_bm);
    return 0;
}
