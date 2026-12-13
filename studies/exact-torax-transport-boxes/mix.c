/* Cleared quadratic forms for the two compressed paths in MIX.md. */
#include <stdio.h>
#include <stdlib.h>

typedef long long Z;
typedef struct { Z rr, rs, ss; } Form; /* rs is the off-diagonal entry */

static void check(int ok, const char *why)
{
    if (!ok) {
        fprintf(stderr, "mix: %s\n", why);
        exit(EXIT_FAILURE);
    }
}

static Z det(Form x)
{
    return x.rr * x.ss - x.rs * x.rs;
}

static Form difference(Z p, Form x, Z q, Form y)
{
    return (Form){p*x.rr - q*y.rr, p*x.rs - q*y.rs, p*x.ss - q*y.ss};
}

static int psd(Form x)
{
    return x.rr >= 0 && x.ss >= 0 && det(x) >= 0;
}

static Z value(Form x, Z r, Z s)
{
    return r*r*x.rr + 2*r*s*x.rs + s*s*x.ss;
}

/* Mass norm, then face energies for fluxes (2r, 2r+s). */
static const Form norm = {6, 2, 2};
static const Form mass = {8, 2, 1}, energy = {12, 2, 1}, compliance = {6, 2, 1};

static void secant(Z p, Z q, Z r, Z s)
{
    /* M = p/q, S = r/s. The matrices below share the scale q*s. */
    Form den = difference(p*r, norm, q*s, mass);
    Form num = difference(p*s, mass, q*s, energy);
    Form slack = difference(1, den, 1, num);
    Form exact = difference(r, norm, s, compliance);
    check(den.rr > 0 && det(den) > 0 && psd(slack), "secant forms");
    int valid = p >= 2*q;
    if (valid) {
        check(det(slack) == 0 && psd(exact), "sharp compliance test");
    } else {
        check(exact.rr < 0, "false upper endpoint");
    }
    printf("mix M=%lld/%lld S=%lld/%lld %s slack=%lld,%lld,%lld\n",
           p, q, r, s, valid ? "Cmax=1" : "rejected", slack.rr, slack.rs, slack.ss);
}

static void recovery(void)
{
    /* E = 2(r-s)^2 + 4(r+s)^2, with the core already flattened. */
    Form e = {6, 2, 6}, single = {5, 3, 5};
    check(det(norm) > 0 && det(difference(1, e, 1, norm)) == 0 &&
          det(difference(1, e, 4, norm)) == 0, "generalised eigenvalues");
    /* N adj(E) N = det(E) times the exact compliance. */
    Form adj = {e.ss, -e.rs, e.rr};
    Z rr = value(adj, norm.rr, norm.rs), ss = value(adj, norm.rs, norm.ss);
    Z both = value(adj, norm.rr + norm.rs, norm.rs + norm.ss);
    check(rr == det(e)*compliance.rr && ss == det(e)*compliance.ss &&
          both - rr - ss == 2*det(e)*compliance.rs, "inverse identity");

    int sharp = 0;
    for (int i = 1; i < 7; ++i) {
        int x = i & 1, y = (i >> 1) & 1, z = (i >> 2) & 1;
        int vol = 2*x + y + z;
        int cut = 2*abs(x-y) + abs(y-z);
        if (vol <= 2) {
            check(cut >= vol, "cut ratio");
            sharp |= cut == vol;
        }
    }
    Form first = {2, -2, 2}, second = {4, 4, 4};
    check(psd(first) && psd(second) && det(first) == 0 && det(second) == 0,
          "Weyl minima");
    check(psd(difference(10, single, 7, norm)), "single endpoint lower bound");
    Z trial = value(single, 2, -1), length = value(norm, 2, -1);
    check(sharp && trial == 13 && length == 18, "comparison bounds");
    printf("mix eigen=1,4 factor=7/8 Weyl=0 Cheeger=1/6 single=7/10..%lld/%lld\n",
           trial, length);
    secant(2, 1, 1, 1);
    secant(6, 1, 5, 4);
    secant(7, 4, 24, 25);
}

static void switching(void)
{
    int max_rate2 = 0, max_factor32 = 0;
    for (int a4 = 4; a4 <= 5; ++a4) {
        for (int c = -3; c <= -2; ++c) {
            for (int d = 6; d <= 7; ++d) {
                /* Twice the frozen generator in the (u,v) basis. */
                int x = c + 2*d, y = -c, z = -x, w = a4 + c;
                int tr2 = x + w, det4 = x*w - y*z;
                check(det4 > 0 && 5*tr2 > det4 && 10 > a4 &&
                      5 >= c + d && a4*c < 0, "frozen stability");
                check(x > 0, "mixed rate");
                if (x > max_rate2) max_rate2 = x;
                for (int h16 = 2; h16 <= 5; h16 += 3) {
                    int f = abs(32 - h16*x);
                    if (f > max_factor32) max_factor32 = f;
                }
                if (a4 == 4 && c == -2 && d == 7) {
                    /* 5G = 5I - 2K at h = 2/5. */
                    int tr = 10 - tr2, product = 25 - 5*tr2 + det4;
                    check(tr == -4 && product == 3 && 5 - x == -7, "switch");
                    check(x - 3*y == 6 && z - 3*w == -18 &&
                          x - 2*y == 8 && z - 2*w == -16, "eigenvectors");
                }
            }
        }
    }
    check(max_rate2 == 12 && max_factor32 == 28, "mixed bounds");
    printf("switch limit=1/%d factor=%d/8 h=2/5 frozen=-3/5,-1/5 mixed=-7/5\n",
           max_rate2 / 4, max_factor32 / 4);
}

int main(void)
{
    recovery();
    switching();
    return 0;
}
