#include "continuum_wave.h"

#include <math.h>
#include <string.h>

static const double chain[] = {
    0,.25,.5,.25, .25,0,.25,.5, .5,.25,0,.25, .25,.5,.25,0
};

static int smoothing(void)
{
    /* Row zero has masses 1/4, 1/2, 1/4 at 5, 10, 20 and
       masses 3/4, 1/4 at -2, 2. All thresholds are dyadic. */
    const double x[] = {0,2, 5,2, 10,-2, 20,-2};
    double a[8], b[8], c[8], g[16];
    if (cw_smooth(4, 2, x, chain, a, b, c) ||
        a[0] != 10.78125 || b[0] != 10.625 || c[0] != 11.25 ||
        a[1] != -1.375 || b[1] != -1.5 || c[1] != -1) return __LINE__;
    memcpy(g, chain, sizeof(g));
    g[0] = -0.25;
    g[1] = 0.5;
    if (!cw_smooth(4, 2, x, g, a, b, c)) return __LINE__;
    g[0] = 0;
    if (!cw_smooth(4, 2, x, g, a, b, c)) return __LINE__;
    g[0] = 1;
    double nan = NAN;
    if (!cw_smooth(1, 1, &nan, g, a, b, c) ||
        !cw_smooth(4, 2, x, chain, NULL, b, c)) return __LINE__;
    return 0;
}

static int codec(void)
{
    const int64_t y[] = {71,-20,1,9}, u[] = {1,-2}, v[] = {2,-1};
    const int64_t expect_z[] = {8,-4,-16,8}, expect_g[] = {64,-32,32,0};
    const int64_t expect_e[] = {-1,16,-15,1};
    int64_t z[4], g[4], e[4];
    uint64_t stats[4];
    /* step = 4, period = 32, ties round away from zero. */
    if (cw_wrap(2, 2, 1, 3, 1, 2, y, u, v, z, g, e, stats) ||
        memcmp(z, expect_z, sizeof(z)) || memcmp(g, expect_g, sizeof(g)) ||
        memcmp(e, expect_e, sizeof(e)) || stats[0] != 4515 || stats[1] != 483 ||
        stats[2] != 3 || stats[3] != 38) return __LINE__;
    const int64_t wrapped[] = {40,8,8,8}, plain[] = {8,8,8,8};
    if (cw_fit(2, 2, 1, 3, 1, 2, wrapped, stats) || !stats[0] ||
        stats[1] || stats[2] != 1 || stats[3] != 27) return __LINE__;
    if (cw_fit(2, 2, 1, 3, 1, 2, plain, stats) ||
        stats[0] || stats[1] || stats[2] || stats[3]) return __LINE__;
    if (cw_wrap(2, 2, 0, 3, 1, 2, plain, NULL, NULL, z, g, e, stats) ||
        stats[0] != 256 || stats[1] != 256 || stats[2] || stats[3])
        return __LINE__;
    if (!cw_fit(2, 2, 3, 3, 1, 2, y, stats) ||
        !cw_fit(2, 2, 1, 3, 4, 2, y, stats) ||
        !cw_wrap(2, 2, 1, 3, 1, 2, y, y, v, z, g, e, stats) ||
        !cw_wrap(2, 2, 1, 3, 1, 2, y, u, NULL, z, g, e, stats)) return __LINE__;
    int64_t huge[65*64];
    for (int i = 0; i < 65*64; i++) huge[i] = INT64_C(1) << 26;
    if (cw_fit(65, 64, 0, 8, 3, 2, huge, stats) != -2) return __LINE__;
    if (cw_rank_bound(5, 3, 2, 0.5) != 0.5 ||
        cw_rank_bound(6, 0, 4, 0) != 6 ||
        cw_rank_bound(4, 2, 1, 0.75) != 0 ||
        !isnan(cw_rank_bound(4, 2, 1, 1)) ||
        !isnan(cw_rank_bound(4, 2, 0, 0))) return __LINE__;
    return 0;
}

static int orthogonal(void)
{
    double q[64*64];
    if (cw_haar(64, 19, q) || !cw_haar(65, 19, q) || !cw_haar(2, 19, NULL))
        return __LINE__;
    for (int i = 0; i < 64; i++)
        for (int j = 0; j < 64; j++) {
            double inner = 0;
            for (int k = 0; k < 64; k++) inner += q[i*64+k]*q[j*64+k];
            if (!(fabs(inner - (i == j)) < 1e-13)) return __LINE__;
        }
    int positive = 0;
    for (int i = 0; i < 128; i++) {
        if (cw_haar(2, (uint64_t)i, q)) return __LINE__;
        double det = q[0]*q[3] - q[1]*q[2];
        if (!(fabs(fabs(det)-1) < 1e-14)) return __LINE__;
        positive += (det > 0);
    }
    if (!positive || positive == 128) return __LINE__;
    return 0;
}

static int nulls(void)
{
    /* The rank-one cloud has signs ++++----. Normalized lag correlations
       are 5/8, 2/8 and -1/8 before applying the triangular window. */
    double x[24], table[513*4], repeat[513*4];
    const uint64_t seed = UINT64_C(0xaa12345678432100);
    for (int i = 0; i < 24; i++) x[i] = (i < 12 ? 1 : -1)*(i%3 ? 2 : 1);
    if (cw_nulls(8, 3, x, 512, seed, table) ||
        cw_nulls(8, 3, x, 512, seed, repeat) ||
        memcmp(table, repeat, sizeof(table)) ||
        fabs(table[0] - 2.0/3) > 1e-13 || table[1] != 121.0/512 ||
        fabs(table[2] + 5/(3*sqrt(3))) > 1e-13 || table[3]) return __LINE__;
    int changed[3] = {0};
    for (int i = 1; i <= 512; i++) {
        for (int j = 0; j < 3; j++) {
            double value = table[4*i+j];
            if (!isfinite(value)) return __LINE__;
            changed[j] += fabs(value - table[j]) > 1e-10;
        }
        if (!(table[4*i+3] < 1e-13)) return __LINE__;
    }
    if (!changed[0] || !changed[1] || !changed[2] ||
        cw_nulls(8, 3, x, 512, seed+1, repeat) ||
        !memcmp(table, repeat, sizeof(table)) ||
        !cw_nulls(8, 3, x, 0, seed, repeat)) return __LINE__;
    memset(x, 0, sizeof(x));
    if (!cw_nulls(8, 3, x, 1, seed, repeat)) return __LINE__;
    x[12] = NAN;
    if (!cw_nulls(8, 3, x, 1, seed, repeat)) return __LINE__;
    return 0;
}

static int auxiliary(void)
{
    double x[24], table[33*4], repeat[33*4];
    const double panel[12] = {1};
    const double walk[] = {0,.5,0,.5, .5,0,.5,0, 0,.5,0,.5, .5,0,.5,0};
    int64_t y[12];
    for (int i = 0; i < 24; i++) x[i] = (1+i/6)*(i%3 ? 2 : 1);
    for (int i = 0; i < 12; i++) y[i] = 64;
    if (cw_aux(8, 3, x, 4, panel, chain, walk, 4, y, 32, 9, table) ||
        cw_aux(8, 3, x, 4, panel, chain, walk, 4, y, 32, 9, repeat) ||
        memcmp(table, repeat, sizeof(table)) ||
        fabs(table[0] - 0.5*log(36.01/9.01)/sqrt(3)) > 1e-12 ||
        table[1] != 1.8125 || table[2] != 2 || table[3] != 0) return __LINE__;
    if (!cw_aux(8, 3, x, 1, panel, chain, walk, 4, y, 32, 9, repeat)) return __LINE__;
    y[0] = INT64_MAX;
    if (!cw_aux(8, 3, x, 4, panel, chain, walk, 4, y, 32, 9, repeat)) return __LINE__;
    return 0;
}

int test_kernel(void)
{
    int line = smoothing();
    if (!line) line = codec();
    if (!line) line = orthogonal();
    if (!line) line = nulls();
    if (!line) line = auxiliary();
    return line;
}
