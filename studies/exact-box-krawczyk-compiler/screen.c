/* Exact dyadic input. Each kernel clears denominators before interval work. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef int64_t Z;
typedef struct { Z lo, hi; } Range;
typedef struct { Range axis[3]; } Box;
typedef struct { int n; Z scale, cx, cy, gain; } Family;
typedef struct { uint64_t visits, digest; int emit; } Trace;

static Z larger(Z a, Z b) { return a > b ? a : b; }
static Z square(Z a) { return a*a; }
static Z cube(Z a) { return a*a*a; }

static Range squared(Z lo, Z hi)
{
    Z nearest = larger(0, larger(lo, -hi));
    return (Range){square(nearest), larger(square(lo), square(hi))};
}

/* Lower endpoint of the last leading minor, and its value at the midpoint.
 * The first minors are 2, or 3 and 12a. On the nonnegative trimer domain
 * a strictly positive final lower endpoint forces a > 0. */
static int subdivide(Family f, Box box, int depth, unsigned path, Trace *trace)
{
    Z low, mid, den, sum[3] = {0}, width = 0;
    int split = 0;
    for (int i = 0; i < f.n; ++i) {
        Range t = box.axis[i];
        sum[i] = t.lo + t.hi;
        if (t.hi - t.lo > width) {
            width = t.hi - t.lo;
            split = i;
        }
    }
    /* Evaluate both on the doubled grid to retain half-ticks. */
    Z q = 2*f.scale;
    Range g = box.axis[0], k = box.axis[1];
    if (f.n == 2) {
        Z x = squared(g.lo - f.cx, g.hi - f.cx).lo;
        Z y = squared(k.lo - f.cy, k.hi - f.cy).lo;
        low = 16*(x + y - square(f.gain));
        mid = 4*(square(sum[0] - 2*f.cx) + square(sum[1] - 2*f.cy)
                 - square(2*f.gain));
        den = square(q);
    } else {
        /* Expand det Hermite along its first row, with a = gamma*kappa.
         * q = 256, variables <= 320, so 96*320^6 < 2^57. */
        Z a = 4*g.lo*k.lo, A = 4*g.hi*k.hi;
        low = 96*cube(a) - 64*cube(A) - 27*square(2*box.axis[2].hi)*square(square(q));
        mid = 32*cube(sum[0]*sum[1]) - 27*square(sum[2])*square(square(q));
        den = cube(square(q));
    }
    ++trace->visits;
    trace->digest = trace->digest*31 + (uint64_t)low + (uint64_t)mid;
    int result = low > 0 ? 1 : mid < 0 ? -1 : 0;
    if (result || !depth || !width || width % 2) {
        if (trace->emit)
            printf("leaf %u %d %"PRId64"/%"PRId64" %"PRId64"/%"PRId64"\n",
                   path, result, low, den, mid, den);
        return result;
    }
    Box left = box;
    left.axis[split].hi = box.axis[split].lo = sum[split]/2;
    int l = subdivide(f, left, depth-1, 2*path, trace);
    if (l < 0) return -1;
    int r = subdivide(f, box, depth-1, 2*path+1, trace);
    return l < r ? l : r;
}

enum System { SCALAR, EP2, EP3, CLOCKS };
typedef struct {
    int n;
    Z d, norm, lo[3], hi[3]; /* norm denominator d, endpoint denominator q*d */
    int strict;
} Image;

static int dimension(enum System sys)
{
    return sys == SCALAR ? 1 : sys == EP3 ? 3 : 2;
}

/* f = q^3 F(c/q), j = q^2 F'(c/q), bounds on q^2 F'(X). */
static void compile_system(enum System sys, const Z c[3], Z q, Z r,
                           Z f[3], Z j[3][3], Range bounds[3][3])
{
    Z x = c[0], y = c[1], z = c[2], u = q*q;
    switch (sys) {
    case SCALAR:
        f[0] = x*x*q;
        j[0][0] = 2*x*q;
        break;
    case EP2:
        f[0] = q*(x*x + y*y - u);
        f[1] = 2*x*u;
        j[0][0] = 2*x*q;
        j[0][1] = 2*y*q;
        j[1][0] = 2*u;
        break;
    case EP3:
        f[0] = cube(x) - 2*x*y*q - z*u;
        f[1] = (3*x*x - 2*y*q)*q;
        f[2] = 6*x*u;
        j[0][0] = 3*x*x - 2*y*q;
        j[0][1] = -2*x*q;
        j[0][2] = -u;
        j[1][0] = 6*x*q;
        j[1][1] = -2*u;
        j[2][0] = 6*u;
        break;
    case CLOCKS:
        for (int i = 0; i < 2; ++i) {
            f[i] = q*(c[i]*(96*q-c[i]) - 31*q*c[1-i]);
            j[i][i] = q*(96*q-2*c[i]);
            j[i][1-i] = -31*u;
        }
        break;
    }
    for (int i = 0; i < dimension(sys); ++i)
        for (int h = 0; h < dimension(sys); ++h)
            bounds[i][h] = (Range){j[i][h], j[i][h]};
    if (sys == EP3) {
        Range xx = squared(x-r, x+r);
        bounds[0][0] = (Range){3*xx.lo - 2*q*(y+r), 3*xx.hi - 2*q*(y-r)};
        bounds[0][1] = (Range){-2*q*(x+r), -2*q*(x-r)};
        bounds[1][0] = (Range){6*q*(x-r), 6*q*(x+r)};
    } else {
        for (int i = 0; i < dimension(sys); ++i) {
            int row = sys == CLOCKS ? i : 0;
            Z centre = j[row][i];
            bounds[row][i] = (Range){centre-2*q*r, centre+2*q*r};
        }
    }
}

static Z adjugate(int n, Z j[3][3], Z a[3][3])
{
    if (n == 1) a[0][0] = 1;
    if (n == 2) {
        a[0][0] = j[1][1];
        a[0][1] = -j[0][1];
        a[1][0] = -j[1][0];
        a[1][1] = j[0][0];
    }
    if (n == 3) {
        for (int i = 0; i < n; ++i)
            for (int k = 0; k < n; ++k) {
                int s = (i+1)%3, t = (i+2)%3, u = (k+1)%3, v = (k+2)%3;
                a[i][k] = j[u][s]*j[v][t] - j[v][s]*j[u][t];
            }
    }
    Z det = 0;
    for (int i = 0; i < n; ++i) det += j[0][i]*a[i][0];
    if (det < 0) {
        for (int i = 0; i < n; ++i)
            for (int k = 0; k < n; ++k) a[i][k] = -a[i][k];
        det = -det;
    }
    return det;
}

/* Y = q^2 adj(j)/det(j). The centred box X-c/q is symmetric, so its
 * interval product with one row of I-YJ(X) has radius r*row/(q*d). */
static Image refine(enum System sys, const Z c[3], Z q, Z r)
{
    Z f[3] = {0}, j[3][3] = {{0}}, a[3][3] = {{0}};
    Range bounds[3][3];
    compile_system(sys, c, q, r, f, j, bounds);
    int n = dimension(sys);
    Image out = {.n = n, .strict = 1};
    Z d = adjugate(n, j, a);
    out.d = d;
    if (!d) {
        out.strict = 0;
        return out;
    }
    for (int i = 0; i < n; ++i) {
        Z row = 0, centre = c[i]*d;
        for (int k = 0; k < n; ++k) {
            centre -= a[i][k]*f[k];
            Z lo = i == k ? d : 0, hi = lo;
            for (int h = 0; h < n; ++h) {
                Range v = bounds[h][k];
                Z t = a[i][h];
                lo -= t*(t < 0 ? v.lo : v.hi);
                hi -= t*(t < 0 ? v.hi : v.lo);
            }
            row += larger(-lo, hi);
        }
        out.norm = larger(out.norm, row);
        out.lo[i] = centre - r*row;
        out.hi[i] = centre + r*row;
        if (row >= d || out.lo[i] <= (c[i]-r)*d || out.hi[i] >= (c[i]+r)*d)
            out.strict = 0;
    }
    return out;
}

/* Each rate includes interval classification or a full midpoint inverse
 * and Krawczyk image. The checksum makes both endpoints observable. */
static Z now_ns(void)
{
    struct timespec t;
    if (timespec_get(&t, TIME_UTC) != TIME_UTC) exit(2);
    return (Z)t.tv_sec*1000000000 + t.tv_nsec;
}

static void rate(const char *label, Z start, Trace trace)
{
    Z elapsed = now_ns() - start;
    if (elapsed <= 0 || !trace.visits) exit(2);
    printf("%s boxes=%"PRIu64" ns=%"PRId64" boxes/s=%"PRIu64" checksum=%"PRIu64"\n",
           label, trace.visits, elapsed, trace.visits*1000000000/(uint64_t)elapsed, trace.digest);
}

static int benchmark(void)
{
    Box unit = {{{0, 16384}, {0, 16384}, {0, 0}}};
    Box slab = {{{128, 160}, {128, 160}, {0, 32}}};
    Trace t = {0};
    Z start = now_ns();
    for (int i = 0; i < 16384; ++i) {
        Family dimer = {2, 16384, 64+128*(i%128), 64+128*(i/128), 16};
        if (subdivide(dimer, unit, 24, 1, &t) != -1) return 1;
        slab.axis[2].hi = 16 + 2*(i%9);
        if (subdivide((Family){3, 128, 0, 0, 0}, slab, 24, 1, &t) != 1) return 1;
    }
    rate("Hermite", start, t);
    t = (Trace){0};
    start = now_ns();
    for (int i = 0; i < 524288; ++i) {
        enum System sys = i%2 ? EP2 : EP3;
        Z c[3] = {(i/2)%17-8, (sys == EP2 ? 64 : 0) + (i/34)%17-8, (i/578)%17-8};
        Image k = refine(sys, c, 64, 1 + i%31);
        ++t.visits;
        t.digest = 31*t.digest + (uint64_t)k.norm + (uint64_t)k.strict;
        for (int j = 0; j < k.n; ++j)
            t.digest = 31*t.digest + (uint64_t)k.lo[j] + 3*(uint64_t)k.hi[j];
    }
    rate("Krawczyk", start, t);
    return 0;
}

static Z number(const char *s, Z lo, Z hi)
{
    char *end;
    errno = 0;
    long n = strtol(s, &end, 10);
    if (errno || end == s || *end || n < lo || n > hi) {
        fputs("invalid tick value\n", stderr);
        exit(2);
    }
    return n;
}

static int screen(int argc, char **argv, int n)
{
    /* dimer depth xlo xhi ylo yhi cx cy gain | trimer depth glo ghi klo khi blo bhi */
    if (argc != (n == 2 ? 10 : 9)) return 2;
    int depth = (int)number(argv[2], 0, 24);
    Z limit = n == 2 ? 16384 : 160;
    Family f = {n, n == 2 ? 16384 : 128, 0, 0, 0};
    Box box = {0};
    for (int i = 0; i < n; ++i) {
        box.axis[i].lo = number(argv[3+2*i], 0, limit);
        box.axis[i].hi = number(argv[4+2*i], box.axis[i].lo, limit);
    }
    if (n == 2) {
        f.cx = number(argv[7], 0, limit);
        f.cy = number(argv[8], 0, limit);
        f.gain = number(argv[9], 1, limit);
    }
    Trace t = {.emit = 1};
    int result = subdivide(f, box, depth, 1, &t);
    printf("result %d\n", result);
    return 0;
}

/* EP3 worst case |j|, |bounds| <= 2^16, |f| <= 2^21. Hence
 * |adj| <= 2^33, d <= 3*2^49, row <= 18*2^49, and the endpoint
 * numerators fit signed 64 bits. Other systems have order <= 2
 * and |j|, |bounds| <= 2^16, |f| <= 2^24. */
static int solve(int argc, char **argv, enum System sys)
{
    int n = dimension(sys);
    if (argc != 3+n) return 2;
    Z q = sys == CLOCKS ? 8 : 64, c[3] = {0};
    Z limit = sys == CLOCKS ? 768 : sys == EP3 ? 64 : 128;
    Z r = number(argv[2], 1, q);
    for (int i = 0; i < n; ++i) c[i] = number(argv[3+i], -limit, limit);
    Image k = refine(sys, c, q, r);
    if (!k.d) {
        puts("singular");
        return 0;
    }
    printf("image %d %"PRId64"/%"PRId64, k.strict, k.norm, k.d);
    for (int i = 0; i < n; ++i)
        printf(" %"PRId64"/%"PRId64" %"PRId64"/%"PRId64, k.lo[i], q*k.d, k.hi[i], q*k.d);
    puts("");
    return 0;
}

/* Six-site ring. Compute the two projector energies on integer
 * representatives of the three nonconstant frequency pairs/classes.
 * Replacing every stiff height by the minimum bounds T from below,
 * even when the actual boundary matrix mixes frequencies. */
static int ring(int argc, char **argv)
{
    if (argc != 9) return 2;
    const Z scale = 210;
    Z upper = number(argv[2], scale+1, 4*scale), low = upper;
    for (int i = 0; i < 6; ++i) {
        Z h = number(argv[3+i], scale+1, upper);
        if (h < low) low = h;
    }
    const int modes[][6] = {{2,1,-1,-2,-1,1}, {2,-1,-1,2,-1,-1}, {1,-1,1,-1,1,-1}};
    Z num = 0, den = 1;
    for (int k = 0; k < 3; ++k) {
        Z g = 0, r = 0, mass = 0;
        for (int i = 0; i < 6; ++i) {
            Z x = modes[k][(i+5)%6], y = modes[k][i], z = modes[k][(i+1)%6];
            mass += 6*square(y);
            g += 2*(square(x-y) + square(y-z) + square(z-x));
            r += 3*square(x-z);
        }
        /* g/mass=q, r/mass=r_mode. All three integers <= 216. */
        Z a = upper*square(g), b = mass*(upper*g - (low-scale)*r);
        if (b <= 0) return 1;
        if (!num || a*den < b*num) {
            num = a;
            den = b;
        }
    }
    printf("floor %"PRId64"/%"PRId64"\n", num, den);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc < 2) return 2;
    if (!strcmp(argv[1], "--bench") && argc == 2) return benchmark();
    if (!strcmp(argv[1], "dimer")) return screen(argc, argv, 2);
    if (!strcmp(argv[1], "trimer")) return screen(argc, argv, 3);
    if (!strcmp(argv[1], "scalar")) return solve(argc, argv, SCALAR);
    if (!strcmp(argv[1], "ep2")) return solve(argc, argv, EP2);
    if (!strcmp(argv[1], "ep3")) return solve(argc, argv, EP3);
    if (!strcmp(argv[1], "clocks")) return solve(argc, argv, CLOCKS);
    if (!strcmp(argv[1], "ring")) return ring(argc, argv);
    return 2;
}
