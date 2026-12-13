"""Isolated binary64 baseline. No verifier imports this module."""
from cmath import sqrt
from itertools import product


def unbroken(gamma, kappa, cx, cy):
    # Solve the two-by-two characteristic equation using complex arithmetic.
    z = (gamma - cx) + 1j * (kappa - cy)
    root = sqrt(z * z.conjugate() - (1 / 1024) ** 2)
    return all(lam.imag == 0 and lam.real != 0 for lam in (root, -root))


if __name__ == "__main__":
    for x, y in [(43, 73), (91, 21)]:
        cx, cy = x / 128, y / 128
        if unbroken(cx, cy, cx, cy):
            raise RuntimeError("broken control failed")
        for n in (16, 32, 64):
            grid = [i / (n - 1) for i in range(n)]
            count = sum(unbroken(g, k, cx, cy) for g, k in product(grid, repeat=2))
            if count != n * n:
                raise RuntimeError("unexpected grid hit")
            print(f"({x}/128,{y}/128) {n}x{n} {count}/{n*n} 100% UNBROKEN PT PHASE")
