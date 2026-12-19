/* Outward integer Horner test at h = tick / GRID in [0,1]. */
#include <stdio.h>
#include <stdlib.h>

enum { GRID = 1 << 24, SCALE = 4096 };

static int sign_at(int tick)
{
    /* Enclose SCALE*(2097152-P(h)) using only nonnegative products.
       Each endpoint stays below SCALE*12000000, each product below 2^60. */
    const int add[] = {513872, 5481472, 5472256, 0};
    long long lo = 7385LL*SCALE, hi = lo;
    for (int i = 0; i < 4; ++i) {
        long long c = (long long)add[i]*SCALE;
        lo = lo*tick/GRID + c;
        hi = (hi*tick + GRID-1)/GRID + c;
    }
    const long long target = 2097152LL*SCALE;
    if (hi < target) return 1;
    if (lo > target) return -1;
    fputs("unresolved polynomial sign\n", stderr);
    exit(EXIT_FAILURE);
}

int main(void)
{
    int lo = 0, hi = GRID;
    while (hi-lo > 1) {
        int mid = (lo+hi)/2;
        if (sign_at(mid) > 0) lo = mid;
        else hi = mid;
    }
    if (sign_at(lo) != 1 || sign_at(hi) != -1 || 231LL*lo <= 64LL*GRID)
        return EXIT_FAILURE;
    /* Maximum row sum from h = 64/231 and theta = 1/4. */
    int den = 231 + 8/4, num = den-8;
    if (32*num >= 31*den) return EXIT_FAILURE;
    printf("G ceiling %d %d %d split 64/231 row %d/%d\n", lo, hi, GRID, num, den);
    return 0;
}
