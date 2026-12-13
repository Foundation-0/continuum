"""Binary64 sampling experiment. The independent exact proof is in boxes.py."""

from itertools import product
from math import sqrt
from sys import float_info

PARAMETERS = ((1/8, 1/4), (1/8, 1/4), (1/4, 3/8), (1/16, 1/8), (3/4, 3/2))
CENTRE = tuple((a+b)/2 for a, b in PARAMETERS)
SLICES = (CENTRE, *product(*PARAMETERS))


def sample(x, y, peak, params):
    a, b, w = peak
    theta, e, i, gamma, beta = params
    h = 3/4
    extra = beta/(1 + (w*(x-a))**2 + (w*(y-b))**2)
    e += extra
    i += extra
    # Check M is a strictly row dominant Z-matrix and N is nonnegative.
    if min(e, i, gamma, theta, 1-theta) <= 0:
        raise ArithmeticError("off-diagonal sign")
    smallest = 1.0
    for off in (2*e + gamma, 2*i + 2*gamma):
        loss = 1/8 + off
        if 1 + theta*h*loss <= theta*h*off:
            raise ArithmeticError("implicit dominance")
        smallest = min(smallest, 1 - (1-theta)*h*loss)
    rho = 0.0
    for k in (0, 1, 3):
        u = 1/8 + k*e + gamma
        v = 1/8 + k*i + 2*gamma
        delta = sqrt((u-v)**2 + 8*gamma**2)
        for rate in ((u+v-delta)/2, (u+v+delta)/2):
            rho = max(rho, abs((1-(1-theta)*h*rate)/(1+theta*h*rate)))
    return rho, smallest


def experiment(label, peak):
    for n in (16, 32, 64):
        worst, margin = sample(0.5, 0.5, peak, CENTRE)
        nodes = [j/(n-1) for j in range(n)]
        for x, y, params in product(nodes, nodes, SLICES):
            rho, diag = sample(x, y, peak, params)
            if not (rho < 1 and diag >= 0):
                raise ArithmeticError("sampled a failure")
            worst, margin = max(worst, rho), min(margin, diag)
        if not (worst < 1 and margin > 0):
            raise ArithmeticError("centre or grid")
        print(f"{label} {n}x{n} x {len(SLICES)} + centre  "
              f"max rho={worst:.8f}  min Njj={margin:.8f}")
    rho, diag = sample(*peak[:2], peak, CENTRE)
    if not (rho > 1 and diag < 0):
        raise ArithmeticError("interior control")
    print(f"{label} witness  rho={rho:.8f}  min Njj={diag:.8f}")


if __name__ == "__main__":
    if (float_info.radix, float_info.mant_dig, float_info.max_exp) != (2, 53, 1024):
        raise ArithmeticError("binary64 required")
    experiment("A", (1/4, 3/4, 512))
    experiment("B", (23/128, 109/128, 384))
