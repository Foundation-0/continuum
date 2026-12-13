"""Binary64 counterexample. No result here is used by the rational proof."""
from fractions import Fraction
from sys import float_info


def flux(g):
    if g < 2:
        u = 1 + g*g
        return g*(1 + 25/(3*u)), 1 + 25*(1 - g*g)/(3*u*u)
    if g < 2.5:
        v = 5 - 2*g
        return (7 + v*v)*g/3, (7 + v*v - 4*g*v)/3
    return 7*g/3, 7/3


def newton(g, source):
    for step in range(64):
        q, slope = flux(g)
        if q == source:
            return step, g, slope
        g -= (q - source)/slope
    raise ArithmeticError("Newton did not reach a rounded zero")


if __name__ == "__main__":
    if (float_info.radix, float_info.mant_dig, float_info.max_exp) != (2, 53, 1024):
        raise ArithmeticError("binary64 required")

    # Descend from the exact high state. The two new loads straddle the fold.
    join = Fraction(16, 3)
    delta = Fraction(1, 1 << 54)
    g = 17/8
    if flux(g)[0] != 2057/384:
        raise ArithmeticError("initial state")
    for sign in (1, -1):
        source = float(join + sign*delta)
        if source.as_integer_ratio() != (6004799503160661, 1 << 50):
            raise ArithmeticError("distinct rounded loads")
        steps, g, d = newton(g, source)
        if not (2 < g < 2.5 and d > 0):
            raise ArithmeticError("expected an apparent high state")
        print("binary64", sign, "source", source.hex(), "updates", steps,
              "g", g.hex(), "residual", flux(g)[0] - source)
