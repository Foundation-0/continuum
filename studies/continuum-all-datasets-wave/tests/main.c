#include <stdio.h>

int test_geometry(void);
int test_spectral(void);
int test_kernel(void);

int main(void)
{
    int line = test_geometry();
    if (line) fprintf(stderr, "geometry.c line %d\n", line);
    else if ((line = test_spectral())) fprintf(stderr, "spectral.c line %d\n", line);
    else if ((line = test_kernel())) fprintf(stderr, "kernel.c line %d\n", line);
    return line != 0;
}
