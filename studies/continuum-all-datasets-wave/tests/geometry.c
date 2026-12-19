#include "geometry.h"
#include <math.h>

static int check_tower(void)
{
    const double s[] = {4,1,2, 1,3,0, 2,0,5};
    const double expected[] = {1,12,42,43};
    const double adj[] = {15,-5,-6, -5,16,2, -6,2,11};
    double e[4], q[9], b[9];
    if (cw_tower(3, s, e, q, b)) return __LINE__;
    for (int i = 0; i <= 3; i++)
        if (fabs(e[i] - expected[i]) > 1e-12) return __LINE__;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            double values[] = {i == j, 12*(i == j) - s[i*3+j], adj[i*3+j]};
            for (int m = 0; m < 3; m++) {
                double entry = 0;
                for (int k = 0; k < 3; k++)
                    entry += q[i*3+k]*b[m*3+k]*q[j*3+k];
                if (fabs(entry - values[m]) > 1e-12) return __LINE__;
            }
        }
    return 0;
}

static int check_cat(void)
{
    const double a[] = {1,0,0,4}, c[] = {4,0,0,1};
    const double eye[] = {1,0,0,1}, z[] = {2,1,1,2};
    double m[9], reverse[9], distance;
    if (cw_cat(2, a, c, eye, m) ||
        fabs(m[0] - 0.5*log(2)) > 1e-14 || fabs(m[1]-m[0]) > 1e-14 ||
        m[2] != 0 || !isinf(m[3]) || fabs(m[4]-log(2)) > 1e-14 ||
        m[5] > 1e-14 || fabs(m[6]) > 1e-14 || m[7] > 1e-14 ||
        fabs(m[8] - 0.5*log(1.25)) > 1e-14) return __LINE__;
    if (cw_cat(2, a, z, c, m) || cw_cat(2, z, a, c, reverse) ||
        cw_distance(2, z, a, &distance) || fabs(distance - m[4]) > 1e-13 ||
        fabs(m[0] - reverse[1]) > 1e-13 || fabs(m[1] - reverse[0]) > 1e-13 ||
        fabs(m[0] - m[1] - m[2]) > 1e-13 || m[6] <= 0 ||
        fabs(m[6]-reverse[6]) > 1e-13 || m[7] > 1e-13 || m[8] <= 0)
        return __LINE__;
    return 0;
}

int test_geometry(void)
{
    int line = check_tower();
    if (line) return line;
    line = check_cat();
    if (line) return line;
    const double square[] = {1,1, 1,-1, -1,1, -1,-1};
    const double rank_one[] = {0.5,0.5,0.5,0.5};
    double e[65], s[64*64], w[64*64], stats[4];
    if (cw_caelis(4, 2, square, 1, 0.5, s, e, stats) ||
        fabs(stats[0] - 1) > 1e-14 || stats[1] > 1e-14 ||
        fabs(stats[2] - 4.0/7) > 1e-14 || stats[3] != 1 ||
        fabs(e[2] - 1.0/9) > 1e-14) return __LINE__;
    if (cw_z10(2, rank_one, 0.001, w) ||
        fabs(w[0] + w[1] - 1/sqrt(1.001)) > 1e-12 ||
        fabs(w[0] - w[1] - 1/sqrt(0.001)) > 1e-12 ||
        fabs(w[1] - w[2]) > 1e-14 || fabs(w[0] - w[3]) > 1e-12)
        return __LINE__;

    /* A rank-deficient cloud at maximum order. */
    double x[5*64];
    for (int i = 0; i < 5*64; i++) x[i] = sin(i*0.31) + cos(i*0.19);
    if (cw_caelis(5, 64, x, 1e-8, 0.5, s, e, stats) ||
        stats[1] > 1e-12 || stats[3] || cw_z10(64, s, 0.001, w))
        return __LINE__;
    for (int i = 0; i < 64; i++) {
        double row[64] = {0};
        for (int j = 0; j < 64; j++)
            for (int k = 0; k < 64; k++)
                row[j] += w[i*64+k]*(s[k*64+j] + 0.001*(k==j));
        for (int j = 0; j < 64; j++) {
            double v = 0;
            for (int k = 0; k < 64; k++) v += row[k]*w[k*64+j];
            if (fabs(v-(i==j)) > 1e-12) return __LINE__;
        }
    }
    const double bad[] = {1,2,2,1};
    if (!cw_caelis(1, 65, x, 1, 1, s, e, stats) ||
        !cw_caelis(0, 1, x, 1, 1, s, e, stats) ||
        !cw_caelis(1, 1, x, 0, 1, s, e, stats) ||
        !cw_z10(2, rank_one, 0, w) || !cw_distance(2, bad, rank_one, stats) ||
        !cw_tower(2, bad, e, s, w)) return __LINE__;
    return 0;
}
