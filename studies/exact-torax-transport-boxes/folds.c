/* Integer specialisation of the profile and augmented fold certificates. */
#include <stdio.h>
#include <stdlib.h>

typedef long long Int;
enum { U = 256, R = 1 << 21 };

static void require(int valid, const char *what) {
    if (!valid) {
        fprintf(stderr, "fold check failed: %s\n", what);
        exit(EXIT_FAILURE);
    }
}

static Int sq(Int x) {
    return x * x;
}

static Int cube(Int x) {
    return x * x * x;
}

/* Locate sqrt(n/d) at resolution 2/R, with strict endpoint checks. */
static Int locate(Int n, Int d) {
    Int lo = 0, hi = 6 * (R / 2);
    const Int target = n * sq(R / 2);
    while (hi - lo > 1) {
        const Int m = (hi + lo) / 2;
        if (d * sq(m) < target) {
            lo = m;
        } else {
            hi = m;
        }
    }
    require(d * sq(lo) < target && target < d * sq(hi), "square bracket");
    return lo;
}

static void folds(void) {
    const Int g = locate(7, 3), s = locate(343, 12);
    const Int x = 2 * g + 1, y = 2 * s + 1;
    /* In radii r=1/R, midpoint errors at most 1/2 and 15/16. */
    require(3 * sq(2*x-1) < 7 * sq(2*R) && 7 * sq(2*R) < 3 * sq(2*x+1),
            "gradient centre");
    require(12 * sq(16*y-15) < 343 * sq(16*R)
            && 343 * sq(16*R) < 12 * sq(16*y+15), "source centre");

    /* On [1.52,1.54], 2/5 <= -q'' <= 1/2. For inverse -2 this gives
       K row bounds 1/5 and 3r/4, shifts <= r/2 and 15r/16 + r^2/8. */
    const Int a = 152, b = 154;
    require(a*R < 100*(x-1) && 100*(x+1) < b*R, "upper domain");
    require(5*50*a*(30000-sq(b))*1000000 >= 2*3*cube(10000+sq(b))
            && 2*50*b*(30000-sq(a))*1000000 <= 3*cube(10000+sq(a)),
            "upper curvature");
    require(15LL * R + 14 < 16LL * R, "upper source inclusion");

    /* On [1.99,2.01] both curvatures lie in [1/5,14/5] on their
       respective pieces. Inverse 2/3 gives norm <= max(13/15,14r/5).
       Both residuals vanish exactly at (2,16/3). */
    const Int c = 199, d = 201;
    require(R > 100 && 5*50*c*(sq(c)-30000)*1000000 >= 3*cube(10000+sq(d))
            && 5*50*d*(sq(d)-30000)*1000000 <= 14*3*cube(10000+sq(c))
            && 5*(24*d-4000) <= 14*300, "lower curvature");
    require(2*(3*(1+sq(2))+25) == 16*(1+sq(2))
            && 2*(7+sq(5-2*2)) == 16 && 5*R > 14, "join");
    printf("upper %lld %lld %lld %lld %d\n", g, g+1, s, s+1, R/2);
    printf("lower 2 16/3 %d\n", R);
}

typedef struct {
    Int value, slope, width;
} Image;

/* Unit-radius interval centred at t. Width encloses derivative variation. */
static Image image(Int a, Int b, Int c, Int d, Int t) {
    const Int p = ((a*t + b)*t + c)*t + d;
    const Int dp = (3*a*t + 2*b)*t + c;
    const Int w = llabs(6*a*t + 2*b) + 3*llabs(a);
    return (Image){p, dp, w};
}

static int contracts(Image box) {
    return llabs(box.value) + box.width < llabs(box.slope);
}

static Image profile(int clipped, int s, int k) {
    const Int constant = -s * sq(U);
    if (clipped && k > 2*U) {
        return image(4, -20*U, 32*sq(U), constant, k);
    }
    return image(3, -s, 28*sq(U), constant, k);
}

static void sweep(int clipped, int s) {
    int found = 0;
    for (int k = 1; k < 5*U/2; ++k) {
        if (k == 2*U) {
            continue;
        }
        const Image box = profile(clipped, s, k);
        if (contracts(box)) {
            const int index = box.slope < 0;
            require(index == (found == 1), "inertia");
            printf("profile %d %d %d %lld %lld %lld %d\n",
                   clipped, s, k, box.value, box.slope, box.width, index);
            ++found;
            ++k;  /* skip the overlapping start */
        }
    }
    /* Count by monotonicity between the two critical levels. */
    const Int upper = 12*sq(s) - 343*sq(3*U);
    const int roots = (s == 16*U) ? 2 : 1 + 2*(s > 16*U && upper < 0);
    require(upper != 0 && found + (s == 16*U) == roots, "sweep count");
    printf("roots %d %d %d\n", clipped, s, roots);
}

static void near_join(void) {
    /* For all three perturbations at k=341, the changes in value, slope
       and width are each below one tick. */
    const Image low = profile(1, 16*U, 341);
    require(U*(sq(342)+sq(U)) < (1LL << 50)
            && llabs(low.value) + low.width + 3 < low.slope, "low branch");
    require(!contracts(profile(1, 16*U, 2*U)), "singular scalar");
    printf("near -1 1\n");

    /* Substitute g=2+t/h on the rational side and g=2+t/(2h) on
       the clipped side for S=16/3+2^-54. Clear positive factors. */
    const Int h = 1LL << 27;
    const Image mid = image(3*h, 2*sq(h)-3, -12*h, -15*sq(h), -3);
    const Image high = image(4, 8*h, 0, -24*h, 2);
    require(contracts(mid) && mid.slope < 0, "middle branch");
    require(contracts(high) && high.slope > 0, "high branch");
    printf("near 1 3\n");
    require(16*(1LL << 50) - 3*6004799503160661LL == 1, "rounded source");
    printf("near dyadic 1\n");
}

int main(void) {
    folds();
    for (int clipped = 0; clipped <= 1; ++clipped) {
        for (int s = 4094; s <= 4108; ++s) {
            sweep(clipped, s);
        }
    }
    near_join();
    return 0;
}
