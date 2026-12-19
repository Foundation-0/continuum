/* A specialised seven-parameter enclosure. See BOXES.md for scale and bounds. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef int64_t Int;
typedef struct { int lo, hi; } Range;
enum { X, Y, THETA, ELECTRON, ION, EXCHANGE, STIFF, COUNT };
typedef struct { Range r[COUNT]; } Box;
typedef struct { int x, y, width; } Peak;
typedef struct { Int p, q, r, s; } Step; /* time p/q, test radius r/s */
typedef struct { Int hermite, diff, sum, plus, minus; } Factors;
typedef struct { Factors mode[3]; Int diagonal; } End;
typedef struct { End low, high; char verdict; } Result;

/* Centres in 1/4096 units, inverse widths w/16. */
static const Peak peaks[] = {{1024, 3072, 32}, {736, 3488, 24}};
static const Step steps[] = {{3, 4, 1, 1}, {64, 231, 31, 32}};
static const Box domain = {{{0, 4096}, {0, 4096}, {32, 64},
                            {32, 64}, {64, 96}, {16, 32}, {192, 384}}};

static int max(int a, int b) { return a > b ? a : b; }
static Int square(Int a) { return a*a; }

static Int distance2(Range a, int centre, int near)
{
    int l = a.lo - centre, h = a.hi - centre;
    return square(near ? max(0, max(l, -h)) : max(-l, h));
}

/* Common conductance increment in 1/256 units, rounded out once. */
static Int boost(Box b, Peak peak, int upper)
{
    Int d = distance2(b.r[X], peak.x, upper) + distance2(b.r[Y], peak.y, upper);
    Int denom = 65536 + square(peak.width)*d;
    Range beta = b.r[STIFF];
    return (65536LL*(upper ? beta.hi : beta.lo) + (upper ? denom-1 : 0))/denom;
}

static int edge(Range a, int upper) { return upper ? a.hi : a.lo; }

static End endpoint(Box box, Step t, Int extra, int upper)
{
    Int e = edge(box.r[ELECTRON], upper) + extra;
    Int i = edge(box.r[ION], upper) + extra;
    Int g = edge(box.r[EXCHANGE], upper);
    Int theta = edge(box.r[THETA], !upper);
    Int u = theta*t.p, v = (256-theta)*t.p, d = 65536*t.q;
    End end;
    /* The middle ion row has the largest loss. */
    end.diagonal = d - v*(32 + 2*i + 2*g);
    for (int j = 0; j < 3; ++j) {
        Int k = j == 2 ? 3 : j;
        Int a = 32 + k*e + g, b = 32 + k*i + 2*g;
        Int det = a*b - 2*g*g, trace = a+b;
        /* A z^2 + B z + C = det(r z M - s N) d^2. */
        Int A = t.r*t.r*(d*d + d*u*trace + u*u*det);
        Int B = -t.r*t.s*(2*d*d + d*(u-v)*trace - 2*u*v*det);
        Int C = t.s*t.s*(d*d - d*v*trace + v*v*det);
        end.mode[j] = (Factors){square(a-b) + 8*g*g, A-C, A+C, A+B+C, A-B+C};
    }
    return end;
}

static int passes(End end)
{
    int ok = end.diagonal >= 0;
    for (int j = 0; j < 3; ++j) {
        Factors m = end.mode[j];
        ok &= (m.hermite > 0) & (m.diff > 0) & (m.sum > 0) &
              (m.plus > 0) & (m.minus > 0);
    }
    return ok;
}

static Result screen(Box box, Peak peak, Step t)
{
    End lo = endpoint(box, t, boost(box, peak, 0), 0);
    End hi = endpoint(box, t, boost(box, peak, 1), 1);
    int safe = passes(lo) & passes(hi);
    /* Both extremal pairs straddle -1, so every intermediate pair does. */
    int outside = t.r == t.s && lo.mode[2].minus < 0 && hi.mode[2].minus < 0;
    return (Result){lo, hi, safe ? 'S' : outside ? 'F' : '?'};
}

static void emit(End end)
{
    printf(" %" PRId64, end.diagonal);
    for (int j = 0; j < 3; ++j) {
        Factors m = end.mode[j];
        printf(" %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64,
               m.hermite, m.diff, m.sum, m.plus, m.minus);
    }
}

static void report(Result result)
{
    putchar(result.verdict);
    emit(result.low);
    emit(result.high);
    putchar('\n');
}

static int middle(Range a) { return (a.lo+a.hi)/2; }

static Box around(Box b, int radius)
{
    for (int j = 0; j < COUNT; ++j) {
        int c = middle(b.r[j]);
        b.r[j] = (Range){c-radius, c+radius};
    }
    return b;
}

/* Exploratory cover. Do not infer a pass from an exhausted depth budget. */
static void cover(Box b, Peak peak, int path, int depth, int *found)
{
    Result r = screen(b, peak, steps[0]);
    if (r.verdict != '?' || depth == 12) {
        printf("leaf %d ", path);
        report(r);
        return;
    }
    if (!*found) {
        Box point = around(b, 0);
        Result mid = screen(point, peak, steps[0]);
        if (mid.verdict == 'F') {
            printf("witness %d %d ", point.r[X].lo, point.r[Y].lo);
            report(mid);
            printf("neighbourhood ");
            report(screen(around(b, 1), peak, steps[0]));
            *found = 1;
        }
    }
    for (int j = 0; j < 4; ++j) {
        Box child = b;
        for (int axis = X; axis <= Y; ++axis) {
            Range *a = &child.r[axis];
            if (j & (1 << axis)) a->lo = middle(*a);
            else a->hi = middle(*a);
        }
        cover(child, peak, 4*path+j, depth+1, found);
    }
}

/* 64 x 64 detuning intervals, 64 distinct slices through the other axes. */
static Box sample(int j, Peak peak)
{
    Box b = domain;
    int x = peak.x + j%64 - 32, y = peak.y + (j/64)%64 - 32, z = j/4096;
    b.r[X] = (Range){x, x+1};
    b.r[Y] = (Range){y, y+1};
    b.r[THETA] = (Range){32 + z%16, 64 - z%15};
    b.r[ELECTRON].lo += z%29;
    b.r[ION].hi -= z%23;
    b.r[EXCHANGE].lo += z%16;
    b.r[STIFF] = (Range){192+2*z, 258+2*z};
    if (z%8 == 0) {
        b.r[THETA] = (Range){47, 49};
        b.r[ELECTRON] = (Range){47, 49};
        b.r[ION] = (Range){79, 81};
        b.r[EXCHANGE] = (Range){23, 25};
        b.r[STIFF] = (Range){287-z/8, 289+z/8};
    }
    return b;
}

static uint64_t sum_end(End e)
{
    uint64_t a = (uint64_t)e.diagonal;
    for (int j = 0; j < 3; ++j) {
        Factors f = e.mode[j];
        a = a*37 + (uint64_t)f.hermite + 3*(uint64_t)f.diff + 5*(uint64_t)f.sum
            + 7*(uint64_t)f.plus + 11*(uint64_t)f.minus;
    }
    return a;
}

static int sweep(int timed)
{
    uint64_t checksum = 0, total = 0, safe = 0, fail = 0;
    static char verdicts[1048576];
    clock_t start = clock();
    for (int p = 0; p < 2; ++p) {
        for (int k = 0; k < 2; ++k) {
            for (int j = 0; j < 262144; ++j) {
                Result r = screen(sample(j, peaks[p]), peaks[p], steps[k]);
                checksum = checksum*31 + sum_end(r.low) + 13*sum_end(r.high);
                safe += r.verdict == 'S';
                fail += r.verdict == 'F';
                verdicts[total++] = r.verdict;
            }
        }
    }
    clock_t stop = clock();
    if (timed) {
        if (start == (clock_t)-1 || stop == (clock_t)-1 || stop <= start) return 1;
        uint64_t rate = total*(uint64_t)CLOCKS_PER_SEC/(uint64_t)(stop-start);
        printf("%" PRIu64 " boxes/s\n", rate);
        if (rate < 1000000) return 1;
    } else {
        for (size_t j = 0; j < sizeof verdicts; j += 4096) {
            if (fwrite(verdicts+j, 1, 4096, stdout) != 4096) return 1;
            putchar('\n');
        }
    }
    printf("sweep %" PRIu64 " safe %" PRIu64 " outside %" PRIu64
           " checksum %" PRIu64 "\n", total, safe, fail, checksum);
    return safe < total/2 || !fail || ferror(stdout);
}

static int query(char **args)
{
    int p = strcmp(args[1], "B") == 0;
    int k = strcmp(args[2], "safe") == 0;
    if ((!p && strcmp(args[1], "A")) || (!k && strcmp(args[2], "raw"))) return 2;
    Box b;
    for (int j = 0; j < COUNT; ++j) {
        int v[2];
        for (int h = 0; h < 2; ++h) {
            const char *s = args[3+2*j+h];
            size_t n = strlen(s);
            if (!n || n > 4 || strspn(s, "0123456789") != n) return 2;
            v[h] = atoi(s);
        }
        if (v[0] < domain.r[j].lo || v[1] > domain.r[j].hi || v[1] < v[0]) return 2;
        b.r[j] = (Range){v[0], v[1]};
    }
    report(screen(b, peaks[p], steps[k]));
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--bench")) return sweep(1);
    if (argc == 3 + 2*COUNT) return query(argv);
    if (argc != 1) return 2;
    for (int p = 0; p < 2; ++p) {
        int found = 0;
        printf("%c safe ", 'A'+p);
        report(screen(domain, peaks[p], steps[1]));
        cover(domain, peaks[p], 1, 0, &found);
        if (!found) return 1;
        for (int j = 0; j < 262144; j += 1021) {
            printf("sample %d ", j);
            report(screen(sample(j, peaks[p]), peaks[p], steps[j%2]));
        }
    }
    return sweep(0);
}
