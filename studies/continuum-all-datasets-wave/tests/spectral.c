#include "spectral.h"
#include <math.h>
#include <stddef.h>

int test_spectral(void)
{
    const int64_t singular[] = {1,1,0, 1,1,0, 0,0,2};
    const int64_t bad[] = {0,1, 1,5};
    const int64_t nonsymmetric[] = {2,3, 4,7};
    const int64_t huge[] = {INT64_MAX,0,0, 0,INT64_MAX,0, 0,0,INT64_MAX};
    if (wave_ldl(singular, 3) != 1 || wave_ldl(bad, 2) != 0 ||
        wave_ldl(NULL, 1) != -1 || wave_ldl(huge, 3) != -2 ||
        wave_ldl(nonsymmetric, 2) != -1) return __LINE__;

    const int64_t x[] = {1,0, 0,1, 1,0, 0,1};
    int64_t gram[16], coeff[8];
    double s[4];
    if (wave_matrix_spectrum(x, 4, 2, 1, gram, coeff) ||
        coeff[0] != 4 || coeff[5] != 2 || coeff[6] != 1 ||
        gram[3] != 2 || gram[12] != 2) return __LINE__;
    if (wave_spectrum(x, 4, 2, 2, gram, coeff, s) ||
        coeff[0] != 12 || coeff[1] || coeff[2] != 2 ||
        s[0] != 0.5 || fabs(s[1]-2.0/3) > 1e-14 ||
        fabs(s[2]-4.0/3) > 1e-14 || fabs(s[3]-1.0/36) > 1e-14) return __LINE__;
    if (wave_spectrum(x, 4, 2, 4, gram, coeff, s) != -1 ||
        wave_spectrum(x+1, 1, 1, 0, gram, coeff, s) != -1 ||
        wave_spectrum(huge, 3, 1, 1, gram, coeff, s) != -2) return __LINE__;
    return 0;
}
