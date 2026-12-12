#include "continuum_wave.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

/* Read text to keep the CLI independent of byte order and NumPy. */
static int number(double *v)
{
    char word[128], *end;
    if (scanf("%127s", word) != 1) return -1;
    *v = strtod(word, &end);
    return *end || !isfinite(*v) ? -1 : 0;
}

int main(void)
{
    double rows, cols;
    if (number(&rows) || number(&cols) || rows < 1 || rows > 65536 ||
        cols < 1 || cols > 64 || floor(rows) != rows || floor(cols) != cols) {
        fputs("Expected row and column counts, then a row-major cloud.\n", stderr);
        return 2;
    }
    int n = (int)rows, d = (int)cols;
    double *x = malloc((size_t)n*d*sizeof(*x));
    if (!x) return 1;
    double s[4096], w[4096], e[65], metrics[4];
    for (int i = 0; i < n*d; ++i) {
        if (number(x+i)) {
            free(x);
            return 2;
        }
    }
    int rc = cw_caelis((size_t)n,d,x,1e-8,.5,s,e,metrics);
    free(x);
    if (rc || cw_z10(d,s,.001,w)) return 1;
    printf("{\"pr_d\":%.17g,\"thomson_error\":%.17g,\"dtn\":%.17g,"
           "\"prewhitened\":%s,\"volumes\":[", metrics[0], metrics[1], metrics[2],
           metrics[3] ? "true" : "false");
    for (int i = 1; i <= d; ++i) printf("%s%.17g", i > 1 ? "," : "", e[i]);
    printf("],\"z10\":[");
    for (int i = 0; i < d*d; ++i) printf("%s%.17g", i ? "," : "", w[i]);
    puts("]}");
    return 0;
}
