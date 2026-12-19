/* Exact tree certificate. Distances have denominator n, both measures share
   a total and the two payoff columns use a common non-negative integer scale.
   Translating a column by a constant preserves all the differences below. */
#include <ctype.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { LIMIT = 16384 };

typedef struct {
    uint64_t mu, nu;
    uint32_t payoff[2];
} Leaf;

typedef struct {
    unsigned xy, yz, xz, hat;
    uint32_t gamma, regret;
} Result;

static uint32_t larger(uint32_t x, uint32_t y) {
    return x > y ? x : y;
}

static unsigned distance(unsigned p, unsigned x, unsigned y) {
    if (x == y) return 0;
    unsigned size = 1;
    do {
        x /= p;
        y /= p;
        size *= p;
    } while (x != y);
    return size;
}

/* Prefix imbalance at cut i|i+1 witnesses a discrepant open ball at
   d(i,i+1) since the prefix is a union of such balls. Conversely a
   discrepant ball has an imbalanced prefix at one of its two ends.
   Thus the largest witnessed distance is precisely the infimum. */
static inline Result verify(unsigned p, unsigned n, unsigned width, const Leaf *leaf,
                            unsigned x, unsigned y, unsigned z, uint64_t *mass) {
    Result r = {distance(p, x, y), distance(p, y, z), distance(p, x, z), 0, 0, 0};
    uint32_t best[2] = {0}, restricted[2] = {0};
    int64_t balance = 0;
    unsigned out = 0;
    for (unsigned first = 0; first < n; first += width) {
        uint64_t sum = 0;
        uint32_t lo[2] = {UINT32_MAX, UINT32_MAX}, hi[2] = {0};
        for (unsigned i = first; i < first + width; ++i) {
            sum += leaf[i].mu;
            /* Both partial sums lie in [0, INT64_MAX]. */
            balance += (int64_t)leaf[i].mu - (int64_t)leaf[i].nu;
            if (i + 1 < n && balance != 0)
                r.hat = larger(r.hat, distance(p, i, i + 1));
            for (unsigned j = 0; j < 2; ++j) {
                uint32_t u = leaf[i].payoff[j];
                lo[j] = u < lo[j] ? u : lo[j];
                hi[j] = larger(hi[j], u);
            }
        }
        mass[out++] = sum;
        for (unsigned j = 0; j < 2; ++j) {
            r.gamma = larger(r.gamma, hi[j] - lo[j]);
            best[j] = larger(best[j], hi[j]);
            restricted[j] = larger(restricted[j], leaf[first].payoff[j]);
        }
    }
    for (unsigned j = 0; j < 2; ++j)
        r.regret = larger(r.regret, best[j] - restricted[j]);
    return r;
}

static int valid(Result r) {
    return r.xz <= larger(r.xy, r.yz) && r.xy <= larger(r.xz, r.yz) &&
           r.yz <= larger(r.xy, r.xz) && r.regret <= r.gamma;
}

static void reject(void) {
    fputs("Invalid certificate input\n", stderr);
    exit(EXIT_FAILURE);
}

/* Decimal fields, no signs. Reject overflow before the multiply. */
static uint64_t read_field(uint64_t limit) {
    int c;
    do c = getchar(); while (isspace(c));
    if (!isdigit(c)) reject();
    uint64_t value = 0;
    do {
        unsigned digit = (unsigned)(c - '0');
        if (digit > limit || value > (limit - digit) / 10) reject();
        value = 10 * value + digit;
        c = getchar();
    } while (isdigit(c));
    if (c != EOF && !isspace(c)) reject();
    return value;
}

static void query(void) {
    static Leaf leaf[LIMIT];
    static uint64_t mass[LIMIT];
    unsigned p = (unsigned)read_field(5);
    unsigned n = (unsigned)read_field(LIMIT);
    if ((p != 2 && p != 3 && p != 5) || n < p) reject();
    unsigned size = 1;
    while (size < n) size *= p;
    if (size != n) reject();
    uint64_t num = read_field(UINT64_MAX);
    uint64_t den = read_field(UINT64_MAX);
    if (!num || !den) reject();
    /* First level k with 1/p^k < num/den, capped at singletons. */
    unsigned cells = 1;
    while (cells < n && cells <= den / num) cells *= p;
    unsigned x = (unsigned)read_field(n - 1);
    unsigned y = (unsigned)read_field(n - 1);
    unsigned z = (unsigned)read_field(n - 1);
    uint64_t a = 0, b = 0;
    for (unsigned i = 0; i < n; ++i) {
        leaf[i].mu = read_field(INT64_MAX - a);
        leaf[i].nu = read_field(INT64_MAX - b);
        a += leaf[i].mu;
        b += leaf[i].nu;
        for (unsigned j = 0; j < 2; ++j)
            leaf[i].payoff[j] = (uint32_t)read_field(UINT32_MAX);
    }
    if (!a || a != b) reject();
    Result r = verify(p, n, n / cells, leaf, x, y, z, mass);
    if (!valid(r)) abort();
    printf("%u %u %u %u %" PRIu32 " %" PRIu32, r.xy, r.yz, r.xz, r.hat,
           r.gamma, r.regret);
    for (unsigned i = 0; i < cells; ++i) printf(" %" PRIu64, mass[i]);
    putchar('\n');
}

static uint32_t sample(void) {
    static uint32_t state = 0x2e5611b9;
    state = 1664525u * state + 1013904223u;
    return state >> 1;
}

static double seconds(void) {
    struct timespec t;
    if (!timespec_get(&t, TIME_UTC)) abort();
    return (double)t.tv_sec + 1e-9 * t.tv_nsec;
}

/* One timed operation includes a triple, two cell totals, the measure
   distance, both response ranges and the pure-column best-response loss.
   Start from equal measures, then swap within or across cells. */
static int benchmark(void) {
    enum { count = 128, trials = 1 << 25 };
    Leaf batch[count][4];
    for (unsigned k = 0; k < count; ++k) {
        for (unsigned i = 0; i < 4; ++i) {
            uint32_t weight = sample() + 1;
            uint32_t left = sample();
            batch[k][i] = (Leaf){weight, weight, {left, sample()}};
        }
        unsigned swap = k % 3;
        batch[k][0].nu = batch[k][swap].mu;
        batch[k][swap].nu = batch[k][0].mu;
    }

    uint64_t checksum = 0;
    double start = seconds();
    for (unsigned i = 0; i < trials; ++i) {
        Leaf *leaf = batch[i % count];
        leaf[1].payoff[0] ^= i;
        uint64_t mass[2];
        Result r = verify(2, 4, 2, leaf, (i >> 7) & 3, (i >> 9) & 3, (i >> 11) & 3, mass);
        if (!valid(r)) abort();
        checksum += mass[0] + 3 * mass[1] + r.xy + r.yz + r.xz + r.hat + r.gamma + r.regret;
    }
    double elapsed = seconds() - start;
    if (elapsed <= 0) abort();
    printf("%d four-leaf certificates, %.0f/s, checksum %" PRIu64 "\n",
           trials, trials / elapsed, checksum);
    int passed = trials / elapsed >= 3e7;

    /* Report the larger tree separately. Each ordered pair transports
       one unit of mass. All 16 cell totals enter the checksum. */
    enum { n = 256, rounds = 1 << 18 };
    Leaf bank[n];
    for (unsigned j = 0; j < n; ++j) {
        uint32_t weight = sample() + 1;
        uint32_t left = sample();
        bank[j] = (Leaf){weight, weight, {left, sample()}};
    }
    checksum = 0;
    start = seconds();
    for (unsigned i = 0; i < rounds; ++i) {
        unsigned x = i % n, y = (i / n) % n, z = sample() % n;
        --bank[x].nu;
        ++bank[y].nu;
        bank[z].payoff[0] ^= i;
        uint64_t masses[16];
        Result r = verify(2, n, 16, bank, x, y, z, masses);
        if (!valid(r) || r.hat != r.xy) abort();
        checksum += (uint64_t)r.xy + r.yz + r.xz + r.hat + r.gamma + r.regret;
        for (unsigned j = 0; j < 16; ++j) checksum += (j + 1) * masses[j];
        ++bank[x].nu;
        --bank[y].nu;
    }
    elapsed = seconds() - start;
    if (elapsed <= 0) abort();
    printf("%d 256-leaf certificates, %.0f/s, %.0f leaves/s, checksum %" PRIu64 "\n",
           rounds, rounds / elapsed, n * rounds / elapsed, checksum);
    return passed && n * rounds / elapsed >= 3e7 ? EXIT_SUCCESS : EXIT_FAILURE;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--bench")) return benchmark();
    if (argc != 1) reject();
    uint64_t queries = read_field(UINT32_MAX);
    for (uint64_t i = 0; i < queries; ++i) query();
    int c;
    do c = getchar(); while (isspace(c));
    if (c != EOF || ferror(stdin) || ferror(stdout)) reject();
    return EXIT_SUCCESS;
}
