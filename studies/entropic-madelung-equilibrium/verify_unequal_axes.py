"""Spin inside the clock wall when the two equal axes of the 3-sphere are made unequal.

    ds^2 = -dt^2 + a^2 dz^2 + (r1^2 s1^2 + r2^2 s2^2 + b^2 (s3 + w dz)^2) / 4,   d s1 = -s2 s3, and cyclic.

Checks the peer audit of CLOCK_WALL.md (#103, commit d47c8ab, items S1j and S5) with separate code.
J is conserved only for r1 = r2. Then checks that charge q still protects the interior (Theorem 11). The light field is
A_z dz + u s3, because a charge in a turning interior makes a magnetic field. Run with python3 -I -B verify_unequal_axes.py (numpy, sympy).
"""
import numpy as np
import sympy as sp


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)
    print("ok  " + what)


def curvature_of_slice():
    """Ricci scalar of the slice from the structure constants of an orthonormal frame."""
    a, l1, l2, l3, w = v = sp.symbols("a l1 l2 l3 w", positive=True)          # l = half an axis
    # e_z = (d_z - w X3)/a, e_i = X_i/l_i, [X1,X2] = X3 and cyclic
    c = sp.MutableDenseNDimArray.zeros(4, 4, 4)                                # [e_i, e_j] = c[i,j,k] e_k

    def put(i, j, k, x):
        c[i, j, k] += x
        c[j, i, k] -= x
    l = (None, l1, l2, l3)
    for i, j, k in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
        put(i, j, k, l[k] / (l[i] * l[j]))
    put(0, 1, 2, -w / a * l2 / l1)
    put(0, 2, 1, w / a * l1 / l2)
    R4 = range(4)
    need(all(sp.simplify(sum(c[i, j, m] * c[m, k, n] + c[j, k, m] * c[m, i, n] + c[k, i, m] * c[m, j, n] for m in R4)) == 0
             for i in R4 for j in R4 for k in R4 for n in R4), "the frame satisfies the Jacobi identity")
    G = lambda i, j, k: (c[i, j, k] - c[j, k, i] + c[k, i, j]) / 2             # <D_i e_j, e_k>
    ric = lambda j, k: sum(G(j, k, m) * G(i, m, i) - G(i, k, m) * G(j, m, i) - c[i, j, m] * G(m, k, i)
                           for i in R4 for m in R4)
    R = sp.simplify(sum(ric(j, j) for j in R4))
    A, B, C = l1**2, l2**2, l3**2
    want = (2 * (A * B + B * C + C * A) - A**2 - B**2 - C**2) / (2 * A * B * C) - w**2 * (A - B)**2 / (2 * a**2 * A * B)
    need(sp.simplify(R - want) == 0, "curvature of the slice; the frame dragging enters as -w^2 (r1^2-r2^2)^2 / (2 a^2 r1^2 r2^2)")
    r = sp.symbols("r", positive=True)
    need(sp.simplify(want.subs({l1: r / 2, l2: r / 2, l3: r / 2}) - 6 / r**2) == 0, "round sphere: 6/r^2")
    vol = 8 * a * l1 * l2 * l3                                                 # a r1 r2 b
    torque = sp.diff(vol * want, w)
    r1, r2, b = 2 * l1, 2 * l2, 2 * l3
    need(sp.simplify(torque + b * w * (r1**2 - r2**2)**2 / (a * r1 * r2)) == 0, "dJ/dt = -b w (r1^2 - r2^2)^2 / (a r1 r2)")


# State: x = ln(a, r1, r2, b), s = the four stretching rates without their mean, J, w, phi, u, p = momentum of u.
def parts(x, J, w):
    """Curvature R, energy S of the frame dragging, and the derivative of R + S with respect to x at fixed dw/dt."""
    a, r1, r2, b = np.exp(x)
    A, B, C = r1 * r1, r2 * r2, b * b
    P, D = 2 / (A * B * C), 2 * (A * B + B * C + C * A) - A * A - B * B - C * C
    W = w * w * (A - B)**2 / (2 * a * a * A * B)
    S = 2 * J * J / (A * B * C * C)
    dW = w * w * (A * A - B * B) / (a * a * A * B)
    dR3 = np.array([0, 4 * A * (B + C - A), 4 * B * (A + C - B), 4 * C * (A + B - C)]) * P - 2 * P * D * np.array([0, 1, 1, 1])
    return P * D - W, S, dR3 + np.array([2 * W, -dW, dW, 0]) + S * np.array([-2, 0, 0, 2])


def light(x, q, u, p):
    """Energy of the light field: electric along z, electric along s3, magnetic."""
    a, r1, r2, b = np.exp(x)
    return (q / (r1 * r2 * b))**2, (p * b / (2 * a * r1 * r2 * b))**2, (4 * u / (r1 * r2))**2


def clock(phi, Ec):
    if Ec is None:                                                             # general relativity
        return .75 * phi * phi, -phi
    c = np.sqrt(.75 / Ec)
    return Ec * np.sin(c * phi)**2, -(2 / 3) * Ec * c * np.sin(2 * c * phi)    # E and K = -(2/3) E'


def flow(y, Ec, q=0.):
    x, s, J, w, phi, u, p = y[:4], y[4:8], y[8], y[9], y[10], y[11], y[12]
    a, r1, r2, b = np.exp(x)
    E, K = clock(phi, Ec)
    R, S, G = parts(x, J, w)
    e1, e2, m = light(x, q, u, p)
    G = G + 2 * np.array([-e1, m, m, -e2])
    vol, dw = a * r1 * r2 * b, 4 * a * J / (r1 * r2 * b**3)
    du = p * b * b / (4 * vol)
    return np.concatenate([s + K / 4, -K * s + (G - G.mean()) / 2,
                           [-b * w * (r1 * r1 - r2 * r2)**2 / (a * r1 * r2) - 2 * q * du, dw,
                            s @ s + S + (2 * e1 + 2 * e2 + m + E) / 3, du, q * dw - 16 * vol * u / (r1 * r2)**2]])


def error(y, Ec, q=0.):
    """Constraint shear + frame dragging = R + E, relative to its largest term."""
    R, S, _ = parts(y[:4], y[8], y[9])
    E, sh = clock(y[10], Ec)[0], y[4:8] @ y[4:8] + sum(light(y[:4], q, y[11], y[12]))
    return abs(sh + S - R - E) / (sh + S + E + abs(R))


def start(J, beta, q=0.):
    """The slice K = 0 of the Myers-Perry hole with M = 1, then r1, r2 = r e^(+-beta) and rates rescaled."""
    A = J / 4
    r2 = (2 + np.sqrt(4 - 6 * A * A)) / 3                                      # r^2 where K = 0
    r, h, v = np.sqrt(r2), np.sqrt(r2 + 2 * A * A / r2), np.sqrt(2 / r2 - 1 - 2 * A * A / r2**2)
    hr, hb = -v / r, -v * (r - 2 * A * A / r**3) / h**2
    s = np.array([-2 * hr - hb, hr, hr, hb])
    x = np.log([r * v / h, r * np.exp(beta), r * np.exp(-beta), h])
    y = np.concatenate([x, s, [J, 0., 0., 0., 0.]])
    if beta or q:
        R, S, _ = parts(x, J, 0.)
        S += light(x, q, 0., 0.)[0]
        if R <= S:
            raise SystemExit("FAILED: the deformed slice does not exist")
        y[4:8] *= np.sqrt((R - S) / (s @ s))
    return y


def follow(J, Ec, beta, T, fine, q=0., stop=.3):
    y, t, worst, least = start(J, beta, q), 0., 0., np.inf
    size = (lambda y: np.exp(y[1:4].mean())) if q else (lambda y: np.exp(y[1:4].max()))   # what the floor limits
    first = error(y, Ec, q)
    while t < T:
        low = np.exp(-y[1:4].min())
        a, r1, r2, b = np.exp(y[:4])
        dt = fine / (np.sqrt(y[4:8] @ y[4:8] + parts(y[:4], y[8], y[9])[1] + sum(light(y[:4], q, y[11], y[12]))) + (4 * b / (r1 * r2) if q else 0) + low * max(1, b * low, r1 / r2, r2 / r1) + (Ec or 1)**.5 * .3
                     + abs(y[9]) * (r1 / r2 + r2 / r1) / a * (abs(r1 - r2) / r1 > 1e-12))
        k1 = flow(y, Ec, q)
        k2 = flow(y + dt / 2 * k1, Ec, q)
        k3 = flow(y + dt / 2 * k2, Ec, q)
        k4 = flow(y + dt * k3, Ec, q)
        y, t = y + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4), t + dt
        worst, least = max(worst, error(y, Ec, q)), min(least, size(y))
        if np.exp(y[1:4].max()) < stop * floor(J, Ec) or not worst < 1e-3:
            break
    return t, y, first, worst, least


def floor(J, Ec):
    return np.sqrt((np.sqrt(16 + 2 * Ec * abs(J)**(2 / 3)) - 4) / Ec)          # Theorem 5


def charge_floor(q, Ec):
    """Theorem 11: Ec v^6 + 6 v^4 >= q^2 for the geometric mean v of the three axes."""
    lo, hi = 0., 1. + q
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if Ec * mid**3 + 6 * mid * mid < q * q else (lo, mid)
    return np.sqrt(hi)


def charged():
    X = np.exp(np.random.default_rng(1).uniform(-4, 4, (100000, 3)))
    A, B, C = (X**2).T
    R = (2 * (A * B + B * C + C * A) - A * A - B * B - C * C) * 2 / (A * B * C)
    need((R <= 18 / (A + B + C) * (1 + 1e-9)).all() and (18 / (A + B + C) <= 6 / (A * B * C)**(1 / 3) * (1 + 1e-9)).all(),
         "curvature of the 3-sphere <= 18 / (sum of the squared axes) <= 6 / (geometric mean)^2, on 100000 random shapes")
    t, y, first, worst, _ = follow(2, 30, 0, 6, .03, .3)
    need(max(first, worst) < 1e-5 and abs(y[8] + .6 * y[11] - 2) < 1e-6 and abs(y[8] - 2) > .01,
         "equal axes with charge: the spin of hole and light together is conserved")
    print("     J     Ec   beta     q     t   J at the end   smallest geometric mean of the axes   floor (Theorem 11)   constraint")
    for J, Ec, beta, q, T in ((2, 30, .2, .1, 12), (2, 30, .2, .5, 12), (.4, 1000, .3, .02, 4), (.4, 1000, .05, .1, 7), (0, 30, .2, .3, 8)):
        (_, _, _, _, other), (t, y, first, worst, least) = (follow(J, Ec, beta, T, f, q, 0.) for f in (.06, .03))
        print("%6.2g %6g %6.2f %5.2f %5.0f   %10.2e   %8.4f   %8.4f   %.0e" % (J, Ec, beta, q, t, y[8], least, charge_floor(q, Ec), worst), flush=True)
        need(max(first, worst) < 1e-5 and abs(other / least - 1) < 5e-3 and least > charge_floor(q, Ec) and t >= T, "unequal axes with charge: the interior stays above the floor")


def main():
    curvature_of_slice()
    x, h = np.array([.1, -.3, .2, .05]), 1e-5
    a, r1, r2, b = np.exp(x)
    wd = 4 * a * .7 / (r1 * r2 * b**3)

    def lag(x):                                                                # R + frame dragging at fixed dw/dt
        a, r1, r2, b = np.exp(x)
        return parts(x, .7, .4)[0] + b * b * wd * wd / (8 * a * a)
    num = np.array([(lag(x + h * e) - lag(x - h * e)) / (2 * h) for e in np.eye(4)])
    need(abs(num - parts(x, .7, .4)[2]).max() < 1e-8, "forces are the derivatives of the action")
    print("     J     Ec   beta    end t   J at the end   largest axis at the end / floor of Theorem 5   constraint")
    for J, Ec, beta, T in ((2, 30, 0, 6), (2, 30, .1, 26), (2, 30, .2, 10), (.4, 1000, .05, 8), (.4, 1000, .3, 8)):
        (t0, y0, _, _, _), (t, y, first, worst, least) = (follow(J, Ec, beta, T, f) for f in (.06, .03))
        top, low = np.exp(y[1:4].max()), floor(J, Ec)
        print("%6.2g %6g %6.2f %8.3f   %10.2e   %8.3g   %.0e" % (J, Ec, beta, t, y[8], top / low, worst), flush=True)
        need(max(first, worst) < 1e-5 and abs(t0 / t - 1) < 2e-3, "accuracy")
        if beta:
            need(abs(y[8]) < .01 * J and top < .31 * low, "unequal axes: J is lost and all three axes fall below the floor")
        else:
            need(abs(y[8] / J - 1) < 1e-12 and least > low, "equal axes: J is conserved and Theorem 5 holds")
    charged()
    print("PASS")


if __name__ == "__main__":
    main()
