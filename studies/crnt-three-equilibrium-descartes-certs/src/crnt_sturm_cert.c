/* Exact integer / rational CRNT real-root certifier (strict C11).
 *
 * Descartes sign-variation upper bound, exact Sturm positive-root count,
 * cubic/quartic discriminants, and Routh-Hurwitz stability sign certificates
 * over __int128 integers and reduced rational fractions.  Zero floating point
 * in the exact path; bit-exact with python/verify_crnt_roots.py on the shared
 * integer battery.  No bare assert: failures return nonzero exit codes.
 *
 * Modes:
 *   (default) / --stdin   read "TAG c0 c1 ..." lines, print one result per line
 *   --bench               Descartes throughput benchmark (checks/s)
 *   --selftest            embedded known-answer battery, nonzero on any failure
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* __int128 is a GCC/Clang extension; scope the pedantic suppression to the
 * typedefs so the rest of the file stays strictly ISO C11 under -pedantic. */
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wpedantic"
#endif
typedef __int128 i128;
typedef unsigned __int128 u128;
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif

#define MAXD 8

/* ------------------------------------------------------------------ */
/* Integer helpers.                                                    */
/* ------------------------------------------------------------------ */
static i128 iabs(i128 x) { return x < 0 ? -x : x; }

static i128 igcd(i128 a, i128 b) {
    a = iabs(a);
    b = iabs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int isign(i128 x) { return (x > 0) - (x < 0); }

static void print_i128(i128 v) {
    char buf[64];
    int n = 0;
    int neg = 0;
    u128 u;
    if (v < 0) {
        neg = 1;
        u = (u128)(-(v + 1)) + 1u;
    } else {
        u = (u128)v;
    }
    if (u == 0) {
        buf[n++] = '0';
    }
    while (u > 0) {
        buf[n++] = (char)('0' + (int)(u % 10u));
        u /= 10u;
    }
    if (neg) {
        putchar('-');
    }
    while (n > 0) {
        putchar(buf[--n]);
    }
}

/* ------------------------------------------------------------------ */
/* Reduced rational fractions (den > 0).                               */
/* ------------------------------------------------------------------ */
typedef struct {
    i128 num;
    i128 den;
} Frac;

static Frac fr(i128 n, i128 d) {
    Frac f;
    if (d < 0) {
        n = -n;
        d = -d;
    }
    i128 g = igcd(n, d);
    if (g == 0) {
        g = 1;
    }
    f.num = n / g;
    f.den = d / g;
    return f;
}

static Frac fi(i128 n) { return fr(n, 1); }
static Frac fsub(Frac a, Frac b) { return fr(a.num * b.den - b.num * a.den, a.den * b.den); }
static Frac fmul(Frac a, Frac b) { return fr(a.num * b.num, a.den * b.den); }
static Frac fdiv(Frac a, Frac b) { return fr(a.num * b.den, a.den * b.num); }
static Frac fneg(Frac a) { return fr(-a.num, a.den); }
static int fsign(Frac a) { return isign(a.num); }

/* ------------------------------------------------------------------ */
/* Polynomials over Frac, coefficients indexed by degree.              */
/* ------------------------------------------------------------------ */
typedef struct {
    int deg;
    Frac c[MAXD + 1];
} Poly;

static Poly ptrim(Poly p) {
    while (p.deg > 0 && fsign(p.c[p.deg]) == 0) {
        p.deg--;
    }
    return p;
}

static int piszero(Poly p) { return p.deg == 0 && fsign(p.c[0]) == 0; }

static Poly pder(Poly p) {
    Poly d;
    if (p.deg == 0) {
        d.deg = 0;
        d.c[0] = fi(0);
        return d;
    }
    d.deg = p.deg - 1;
    for (int i = 1; i <= p.deg; i++) {
        d.c[i - 1] = fmul(fi(i), p.c[i]);
    }
    return ptrim(d);
}

static Poly prem(Poly a, Poly b) {
    Poly r = a;
    while (r.deg >= b.deg && !piszero(r)) {
        int shift = r.deg - b.deg;
        Frac factor = fdiv(r.c[r.deg], b.c[b.deg]);
        for (int i = 0; i <= b.deg; i++) {
            r.c[shift + i] = fsub(r.c[shift + i], fmul(factor, b.c[i]));
        }
        r = ptrim(r);
    }
    return r;
}

static int sign_variations(const int *s, int n) {
    int v = 0;
    int prev = 0;
    for (int i = 0; i < n; i++) {
        if (s[i] == 0) {
            continue;
        }
        if (prev != 0 && s[i] != prev) {
            v++;
        }
        prev = s[i];
    }
    return v;
}

/* Exact Sturm positive-root count: V(0) - V(+inf). */
static int sturm_positive(Poly p) {
    Poly seq[MAXD + 2];
    int ns = 0;
    seq[ns++] = ptrim(p);
    seq[ns++] = pder(p);
    while (!piszero(seq[ns - 1])) {
        Poly r = ptrim(prem(seq[ns - 2], seq[ns - 1]));
        if (piszero(r)) {
            break;
        }
        Poly neg;
        neg.deg = r.deg;
        for (int i = 0; i <= r.deg; i++) {
            neg.c[i] = fneg(r.c[i]);
        }
        seq[ns++] = ptrim(neg);
        if (ns > MAXD + 1) {
            break;
        }
    }
    int s0[MAXD + 2];
    int sinf[MAXD + 2];
    for (int i = 0; i < ns; i++) {
        s0[i] = fsign(seq[i].c[0]);
        sinf[i] = fsign(seq[i].c[seq[i].deg]);
    }
    return sign_variations(s0, ns) - sign_variations(sinf, ns);
}

/* ------------------------------------------------------------------ */
/* Integer Descartes / discriminants / Routh-Hurwitz.                  */
/* ------------------------------------------------------------------ */
static int descartes_int(const i128 *c, int deg) {
    int s[MAXD + 1];
    int n = 0;
    for (int i = deg; i >= 0; i--) {
        s[n++] = isign(c[i]);
    }
    return sign_variations(s, n);
}

static i128 cubic_disc(i128 a0, i128 a1, i128 a2, i128 a3) {
    return 18 * a3 * a2 * a1 * a0 - 4 * a2 * a2 * a2 * a0 + a2 * a2 * a1 * a1
           - 4 * a3 * a1 * a1 * a1 - 27 * a3 * a3 * a0 * a0;
}

static i128 quartic_disc(i128 a0, i128 a1, i128 a2, i128 a3, i128 a4) {
    i128 a0_2 = a0 * a0, a0_3 = a0_2 * a0;
    i128 a1_2 = a1 * a1, a1_3 = a1_2 * a1, a1_4 = a1_3 * a1;
    i128 a2_2 = a2 * a2, a2_3 = a2_2 * a2, a2_4 = a2_3 * a2;
    i128 a3_2 = a3 * a3, a3_3 = a3_2 * a3, a3_4 = a3_3 * a3;
    i128 a4_2 = a4 * a4, a4_3 = a4_2 * a4;
    return 256 * a4_3 * a0_3 - 192 * a4_2 * a3 * a1 * a0_2 - 128 * a4_2 * a2_2 * a0_2
           + 144 * a4_2 * a2 * a1_2 * a0 - 27 * a4_2 * a1_4
           + 144 * a4 * a3_2 * a2 * a0_2 - 6 * a4 * a3_2 * a1_2 * a0
           - 80 * a4 * a3 * a2_2 * a1 * a0 + 18 * a4 * a3 * a2 * a1_3
           + 16 * a4 * a2_4 * a0 - 4 * a4 * a2_3 * a1_2 - 27 * a3_4 * a0_2
           + 18 * a3_3 * a2 * a1 * a0 - 4 * a3_3 * a1_3 - 4 * a3_2 * a2_3 * a0
           + a3_2 * a2_2 * a1_2;
}

/* Monic characteristic polynomial, low -> high, leading coefficient 1. */
static int rh2(i128 a0, i128 a1) { return (a1 > 0 && a0 > 0) ? 1 : 0; }

static int rh3(i128 a0, i128 a1, i128 a2) {
    return (a2 > 0 && a0 > 0 && a2 * a1 > a0) ? 1 : 0;
}

/* ------------------------------------------------------------------ */
/* Input parsing / dispatch.                                           */
/* ------------------------------------------------------------------ */
static Poly poly_from_ints(const i128 *c, int deg) {
    Poly p;
    p.deg = deg;
    for (int i = 0; i <= deg; i++) {
        p.c[i] = fi(c[i]);
    }
    return ptrim(p);
}

static int parse_line(char *line, char *tag, i128 *c) {
    char *tok = strtok(line, " \t\r\n");
    if (tok == NULL) {
        return -1;
    }
    tag[0] = tok[0];
    tag[1] = tok[1];
    tag[2] = '\0';
    int n = 0;
    tok = strtok(NULL, " \t\r\n");
    while (tok != NULL && n <= MAXD) {
        c[n++] = (i128)strtoll(tok, NULL, 10);
        tok = strtok(NULL, " \t\r\n");
    }
    return n;
}

static int run_stdin(void) {
    char line[512];
    char tag[3];
    i128 c[MAXD + 1];
    while (fgets(line, sizeof(line), stdin) != NULL) {
        int n = parse_line(line, tag, c);
        if (n < 0) {
            continue;
        }
        int deg = n - 1;
        if (tag[0] == 'D') {
            printf("%d\n", descartes_int(c, deg));
        } else if (tag[0] == 'S') {
            Poly p = poly_from_ints(c, deg);
            printf("%d\n", sturm_positive(p));
        } else if (tag[0] == 'C' && tag[1] == '3') {
            print_i128(cubic_disc(c[0], c[1], c[2], c[3]));
            putchar('\n');
        } else if (tag[0] == 'C' && tag[1] == '4') {
            print_i128(quartic_disc(c[0], c[1], c[2], c[3], c[4]));
            putchar('\n');
        } else if (tag[0] == 'R' && tag[1] == '2') {
            printf("%d\n", rh2(c[0], c[1]));
        } else if (tag[0] == 'R' && tag[1] == '3') {
            printf("%d\n", rh3(c[0], c[1], c[2]));
        } else {
            fprintf(stderr, "unknown tag %s\n", tag);
            return 2;
        }
    }
    return 0;
}

/* ------------------------------------------------------------------ */
/* Throughput benchmark: integer Descartes counts in a tight loop.     */
/* ------------------------------------------------------------------ */
static int run_bench(void) {
    enum { NVEC = 4096 };
    static i128 vecs[NVEC][4];
    unsigned int state = 0x12345678u;
    for (int i = 0; i < NVEC; i++) {
        for (int j = 0; j < 4; j++) {
            state = state * 1664525u + 1013904223u;
            vecs[i][j] = (i128)((int)(state >> 16) % 2001 - 1000);
        }
    }
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    const long TARGET = 60000000L; /* 60M checks */
    volatile long sink = 0;
    long done = 0;
    while (done < TARGET) {
        for (int i = 0; i < NVEC && done < TARGET; i++) {
            sink += descartes_int(vecs[i], 3);
            done++;
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double secs = (double)(t1.tv_sec - t0.tv_sec) + (double)(t1.tv_nsec - t0.tv_nsec) / 1e9;
    double rate = (double)done / secs;
    printf("checks=%ld seconds=%.6f checks_per_sec=%.0f sink=%ld\n", done, secs, rate, (long)sink);
    /* The 20M checks/s floor is a production (-O3) target; sanitizer builds are
     * checked for correctness only, since instrumentation dominates the rate. */
#if !defined(__SANITIZE_ADDRESS__)
    if (rate < 20000000.0) {
        fprintf(stderr, "THROUGHPUT_BELOW_20M\n");
        return 3;
    }
#endif
    return 0;
}

/* ------------------------------------------------------------------ */
/* Embedded known-answer self-test (no bare assert).                   */
/* ------------------------------------------------------------------ */
static int run_selftest(void) {
    int failures = 0;
    /* (x-1)(x-2)(x-3) = x^3-6x^2+11x-6, low->high [-6,11,-6,1]. */
    i128 p1[4] = {-6, 11, -6, 1};
    if (descartes_int(p1, 3) != 3) { failures++; fprintf(stderr, "fail descartes p1\n"); }
    Poly q1 = poly_from_ints(p1, 3);
    if (sturm_positive(q1) != 3) { failures++; fprintf(stderr, "fail sturm p1\n"); }
    if (cubic_disc(p1[0], p1[1], p1[2], p1[3]) != 4) { failures++; fprintf(stderr, "fail disc p1\n"); }
    /* x^3+1: no positive root, disc -27. */
    i128 p2[4] = {1, 0, 0, 1};
    if (descartes_int(p2, 3) != 0) { failures++; fprintf(stderr, "fail descartes p2\n"); }
    Poly q2 = poly_from_ints(p2, 3);
    if (sturm_positive(q2) != 0) { failures++; fprintf(stderr, "fail sturm p2\n"); }
    if (cubic_disc(p2[0], p2[1], p2[2], p2[3]) != -27) { failures++; fprintf(stderr, "fail disc p2\n"); }
    /* (x-1)(x-2)(x-3)(x-4) = x^4-10x^3+35x^2-50x+24. */
    i128 p3[5] = {24, -50, 35, -10, 1};
    Poly q3 = poly_from_ints(p3, 4);
    if (sturm_positive(q3) != 4) { failures++; fprintf(stderr, "fail sturm quartic\n"); }
    if (descartes_int(p3, 4) != 4) { failures++; fprintf(stderr, "fail descartes quartic\n"); }
    /* Routh-Hurwitz. */
    if (rh2(2, 3) != 1) { failures++; fprintf(stderr, "fail rh2 stable\n"); }
    if (rh2(-1, 2) != 0) { failures++; fprintf(stderr, "fail rh2 unstable\n"); }
    if (rh3(6, 11, 6) != 1) { failures++; fprintf(stderr, "fail rh3 stable\n"); }
    if (rh3(1, 1, 1) != 0) { failures++; fprintf(stderr, "fail rh3 unstable\n"); }
    if (failures != 0) {
        fprintf(stderr, "SELFTEST_FAILURES=%d\n", failures);
        return 4;
    }
    printf("SELFTEST_PASS\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--bench") == 0) {
        return run_bench();
    }
    if (argc >= 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    return run_stdin();
}
