"""Solver in time and angle for a charged, spinning black hole interior with the clock wall.  Needs NumPy only.

Units G = c = M = 1.  Slices of constant K, no shift.  phase = 1 is one full period of the wall:
    E = E_c sin^2(pi phase),   K = -sin(2 pi phase)/(2w),   w^2 = 2/(3 E_c),   d phi = (pi/w) d phase.
Metric of a slice, with q = sin^2 Th and the label angle Th carried along the normals:
    M^2 dTh^2 + q X (dphi + Om dz)^2 + (w0^2/X) dz^2,     v = ln X,  L = ln w0,  m = ln M,  p = m'.
Frame fields with their powers of sin Th removed: twist (b, g), light (a, y | u, f).  A field is smooth at the pole.
Points are equally spaced in s; the map Th(s) is rebuilt during the run and puts them where the fields change fastest.
"""
import math
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np

FIELDS = ('v', 'L', 'm', 'p', 'vn', 'Ln', 'b', 'g', 'a', 'y', 'u', 'f')
PAR = dict(v='EE', L='EE', m='EE', p='OO', vn='EE', Ln='EE', b='EO', g='EE', a='EE', y='EO', u='EO', f='EE')


class Basis:
    """Fourier collocation on 0 < s < pi/2.  First letter: even or odd at the pole; second: at the equator."""
    def __init__(b, n):
        b.n, b.s = n, (np.arange(n) + .5) * math.pi / 2 / n
        k, S = np.arange(n), b.s[:, None]
        b.B = {t: b.wave(t, b.s) for t in ('EE', 'EO', 'OO', 'OE')}
        b.I = {t: np.linalg.inv(x) for t, x in b.B.items()}
        dB = {'EE': -2 * k * np.sin(2 * k * S), 'EO': -(2 * k + 1) * np.sin((2 * k + 1) * S),
              'OO': 2 * (k + 1) * np.cos(2 * (k + 1) * S), 'OE': (2 * k + 1) * np.cos((2 * k + 1) * S)}
        b.D = {t: dB[t] @ b.I[t] for t in dB}
        x = k / n
        b.F = {t: b.B[t] @ (np.exp(-36 * x**24)[:, None] * b.I[t]) for t in b.B}       # removes the shortest waves
        b.G = {t: b.B[t] @ (np.exp(-(x / .45)**12)[:, None] * b.I[t]) for t in b.B}    # resolved part, for the step size

    def wave(b, t, s):
        k, S = np.arange(b.n), np.asarray(s)[:, None]
        return {'EE': lambda: np.cos(2 * k * S), 'EO': lambda: np.cos((2 * k + 1) * S),
                'OO': lambda: np.sin(2 * (k + 1) * S), 'OE': lambda: np.sin((2 * k + 1) * S)}[t]()

    def at(b, t, s):
        return b.wave(t, s) @ b.I[t]


def slice_radius(B, a, Q, K):
    """r(Th) of the slice of constant expansion K inside a Kerr-Newman black hole (general relativity)."""
    n, s = B.n, B.s
    sn, c = np.sin(s), np.cos(s)

    def res(r, k):
        rp = B.D['EE'] @ r
        S, Dl = r * r + a * a * c * c, 2 * r - r * r - a * a - Q * Q
        G = Dl - rp**2
        F = np.sqrt(S * G)
        Fp = -S * rp / F
        return B.D['OO'] @ Fp + c / sn * Fp - (2 * r * G + S * (2 - 2 * r)) / (2 * F) - k * S
    r = np.full(n, (3 + math.sqrt(9 - 8 * (a * a + Q * Q))) / 4) - .05 * a * a * math.sqrt(1 - a * a - Q * Q)
    for k in np.linspace(0, K, 1 + int(4 * abs(K))):
        for _ in range(40):
            J = np.empty((n, n))
            z = r.astype(complex)
            for i in range(n):
                z[i] += 1e-30j
                J[:, i] = res(z, k).imag / 1e-30
                z[i] = r[i]
            dr = np.linalg.solve(J, -res(r, k))
            r = r + dr
            if abs(dr).max() < 1e-13:
                break
    return r


class Interior:
    def __init__(I, n, a, Q, Ec):
        I.n, I.a, I.Q, I.Ec, I.B = n, a, Q, Ec, Basis(n)
        I.w = math.sqrt(2 / (3 * Ec)) if Ec else 0.
        I.pre = None
        I.setmap(I.B.s.copy())
        I.start()

    def clock(I, d):
        """E, K and E/E_c.  d = phase minus an integer; without a wall (E_c = 0) d is phi."""
        if not I.Ec:
            return 2 * d * d / 3, -d, 0.
        x = math.pi * d
        E = I.Ec * math.sin(x)**2
        return E, -math.sin(2 * x) / (2 * I.w), E / I.Ec

    def setmap(I, Th):
        B = I.B
        I.Th, I.sn, I.c = Th, np.sin(Th), np.cos(Th)
        I.q, I.cot = I.sn**2, I.c / I.sn
        I.Ts = 1 + B.D['OO'] @ (Th - B.s)
        I.D = {t: B.D[t] / I.Ts[:, None] for t in B.D}
        I.D2 = I.D['OO'] @ I.D['EE']

    def start(I):
        """Exact data on the slice K = 0 of Kerr-Newman."""
        a, Q, D, c, sn, q, cot = I.a, I.Q, I.D, I.c, I.sn, I.q, I.cot
        r = slice_radius(I.B, a, Q, 0.)
        rp = D['EE'] @ r
        S, Dl = r * r + a * a * c * c, 2 * r - r * r - a * a - Q * Q
        nr = -Dl / np.sqrt(S * (Dl - rp**2))                                       # unit normal
        nt = rp * nr / Dl
        P = (r * r + a * a)**2 + Dl * a * a * q
        X, Sr, St, qt = P / S, 2 * r, -2 * a * a * c * sn, 2 * sn * c
        Pr, Pt = 4 * r * (r * r + a * a) + (2 - 2 * r) * a * a * q, Dl * a * a * qt
        v, L, m = np.log(X), .5 * np.log(Dl), .5 * np.log(S * (1 - rp**2 / Dl))
        vn = nr * (Pr / P - Sr / S) + nt * (Pt / P - St / S) + 2 * cot * nt
        Ln = nr * (1 - r) / Dl + cot * nt
        A = Q * a * r / S                                                          # A_phi = q A
        An = nr * (Q * a / S - Q * a * r * Sr / S**2) - nt * Q * a * r * St / S**2 + 2 * cot * nt * A
        ps_r = Q * c * a * a * q * Sr / S**2                                       # dual potential psi
        ps_t = Q * sn * (1 + a * a * q / S) - Q * c * a * a * (qt / S - q * St / S**2)
        fA, fY = 2 * c * A + sn * (D['EE'] @ A), (rp * ps_r + ps_t) / sn
        N0 = -a * (2 * r - Q * Q)                                                  # dragging Om = N0/P
        Or, Ot = -2 * a / P - N0 * Pr / P**2, -N0 * Pt / P**2
        M, w0, R = np.exp(m), np.sqrt(Dl), np.sqrt(X)
        g = X * q * q / (sn * w0) * (nr * Or + nt * Ot) / sn**3
        b = X / (sn * w0) * (rp * Or + Ot) / M
        z = dict(v=v, L=L, m=m, p=D['EE'] @ m, vn=vn, Ln=Ln, b=b, g=g, a=An / R, y=(nr * ps_r + nt * ps_t) / q / R, u=fA / R / M, f=fY / R / M)
        I.y = np.array([z[k] for k in FIELDS])

    def parts(I, d, Y):
        """E, K, E/E_c, 1/M^2, light along and across the slice, twist (in time, in angle), sigma^2"""
        v, L, m, p, vn, Ln, b, g, a, y, u, f = Y
        E, K, sh = I.clock(d)
        tt, tn = I.q * g * g, (I.q * b)**2
        sig = (K - Ln)**2 + .5 * Ln**2 + .5 * (vn - Ln)**2 + .5 * tt - K * K / 3
        return E, K, sh, np.exp(-2 * m), u * u + f * f, I.q * (a * a + y * y), tt, tn, sig

    def lapse(I, Y, iM2, src):
        """-Laplace N + src N = 1.  A stored inverse is refined until the correction is at rounding level."""
        De, Do = I.D['EE'], I.D['OO']
        h, pot, rhs = I.cot + De @ Y[1] - Y[3], src / iM2, 1 / iM2
        if I.pre is not None and I.pre[0] is I.Th:
            _, G, N = I.pre
            best = 1e99
            for _ in range(9):
                dN = De @ N
                c = G @ (rhs - (pot * N - Do @ dN - h * dN))
                e = np.max(np.abs(c / N))
                N = N + c
                if e < 1e-12:
                    I.pre = (I.Th, G, N)
                    return N
                if e > .3 * best or e > .5:
                    if e < 3e-11:
                        I.pre = (I.Th, G, N)
                        return N
                    break
                best = e
        A = -(I.D2 + h[:, None] * De)
        A[np.diag_indices(I.n)] += pot
        G = np.linalg.inv(A)
        N = G @ rhs
        for _ in range(2):
            dN = De @ N
            N = N + G @ (rhs - (pot * N - Do @ dN - h * dN))
        I.pre = (I.Th, G, N)
        return N

    def rhs(I, d, Y):
        """d/dphi of all fields"""
        v, L, m, p, vn, Ln, b, g, a, y, u, f = Y
        q, c, sn = I.q, I.c, I.sn
        E, K, sh, iM2, es, en, tt, tn, sig = I.parts(d, Y)
        N = I.N = I.lapse(Y, iM2, sig + E / 2 + es + en)
        wall = 4 * sh / 3 - N * E * sh
        Np, vp, Lp, gp, fp, ap = (I.D['EE'] @ np.array([N, v, L, g, f, a]).T).T
        G, H = 2 * c + sn * vp, c + sn * Lp
        Gp, Hp, bp, up, yp = (I.D['EO'] @ np.array([G, H, b, u, y]).T).T
        n1, NM, Ni, kp, h = Np / N, N * iM2, N * np.sqrt(iM2), K - Ln, .5 * vp
        k = n1 + Lp - p
        dvn = -N * K * vn + NM * (Gp + G * k) / sn + N * (tt - tn + 2 * (es - en)) + wall
        dLn = -N * K * Ln + NM * (Hp + H * k) / sn + wall
        # Ln' replaced by means of the momentum constraint: removes a growing error at the pole
        Lnp = I.cot * (K - Ln - .5 * vn) + Lp * (K - 1.5 * Ln) - .5 * (vn - Ln) * (vp - Lp) - np.exp(m) * sn * (.5 * q * g * b + 2 * (u * a + f * y))
        dp = Np * kp - N * Lnp
        db = -N * (K - vn) * b + Ni * (gp + g * (n1 + Lp - vp)) / sn
        dg = -N * (vn + kp) * g + Ni * (4 * c * b + sn * (bp + b * (n1 + vp))) - 4 * N * (u * y - a * f)
        da = -N * (K - .5 * vn) * a + Ni * (up + u * (n1 + Lp - h)) / sn - N * (g * f - q * b * y)
        dy = -N * (K - .5 * vn) * y + Ni * (fp + f * (n1 + Lp - h)) / sn + N * (g * u - q * b * a)
        du = -N * (.5 * vn + kp) * u + Ni * (2 * c * a + sn * (ap + a * (n1 + h)))
        df = -N * (.5 * vn + kp) * f + Ni * (2 * c * y + sn * (yp + y * (n1 + h)))
        return np.array([N * vn, N * Ln, N * kp, dp, dvn, dLn, db, dg, da, dy, du, df])

    # ---- measurements
    def integral(I, x):
        """of a field that is odd at the pole and even at the equator, over 0 < Th < pi/2"""
        return float((I.B.I['OE'] @ (x * I.Ts)) @ (1 / (2 * np.arange(I.n) + 1)))

    def area(I, Y):
        """cross-section / 4 pi"""
        return I.integral(np.exp(Y[2] + Y[0] / 2) * I.sn)

    def charges(I, Y):
        """charge, spin, and the size of the terms that cancel in the spin.  The solver does not impose them."""
        v, L, m, p, vn, Ln, b, g, a, y, u, f = Y
        M, R, sn, k = np.exp(m), np.exp(v / 2), I.sn, 2 * np.arange(I.n) + 1
        fA, fY, G = u * R * M * sn, f * R * M * sn, g * R * R * M * sn**3
        co = I.B.I['OE'] @ (fA * I.Ts)
        phi = (1 - np.cos(k * I.B.s[:, None])) @ (co / k)
        return I.integral(fY), I.integral(G - 4 * phi * fY) / 4, float(np.sum((abs(G) + 4 * abs(phi * fY)) * I.Ts) * I.B.s[0] / 2)

    def constraints(I, d, Y):
        """errors of R3 + E = sigma^2 + 2(E^2+B^2) and of the momentum constraint, the sum of the sizes of all terms, and R3"""
        v, L, m, p, vn, Ln, b, g, a, y, u, f = Y
        q, c, sn, De = I.q, I.c, I.sn, I.D['EE']
        E, K, sh, iM2, es, en, tt, tn, sig = I.parts(d, Y)
        Lp, vp, mp = De @ L, De @ v, De @ m
        H, G = c + sn * Lp, 2 * c + sn * vp
        Wss = iM2 * (I.D['EO'] @ H + H * (Lp - mp)) / sn
        R3 = -2 * Wss + .5 * iM2 * G / sn * (2 * Lp - vp) - .5 * tn
        size = abs(R3) + E + sig + 2 * (es + en)
        mom = (-(De @ Ln) + I.cot * (K - Ln - .5 * vn) + Lp * (K - 1.5 * Ln) - .5 * (vn - Ln) * (vp - Lp)) * np.sqrt(iM2) \
            - sn * (.5 * q * g * b + 2 * (u * a + f * y))
        return R3 + E - sig - 2 * (es + en), mom, size, R3

    def measure(I, d, Y):
        v, L, m, p, vn, Ln, b, g, a, y, u, f = Y
        q, c, sn, De, Dq = I.q, I.c, I.sn, I.D['EE'], I.D['EO']
        ham, mom, size, R3 = I.constraints(d, Y)
        E, K, sh, iM2, es, en, tt, tn, sig = I.parts(d, Y)
        Lp, vp, mp = De @ L, De @ v, De @ m
        G, H = 2 * c + sn * vp, c + sn * Lp
        Rff = -.5 * iM2 * (Dq @ G + G * (Lp - mp)) / sn + .5 * tn
        Rtt = -iM2 * (Dq @ H + H * (Lp - mp)) / sn - Rff
        Rft = -.5 * np.sqrt(iM2) * (4 * c * sn * b + q * (Dq @ b + b * vp))
        ric = np.sqrt((R3 - Rff - Rtt)**2 + Rff**2 + Rtt**2 + 2 * Rft**2)
        ds, circ = np.exp(m) * I.Ts, np.exp(v / 2) * sn
        cum = np.cumsum(ds * circ)
        j = int(np.searchsorted(cum, cum[-1] / 2))                                 # half of the cross-section lies below this angle
        Qt, Jt, Js = I.charges(Y)
        x = dict(ham=(abs(ham) / size).max(), mom=(abs(mom) / size).max(), ham_slice=abs(ham).max() / size.max(), mom_slice=abs(mom).max() / size.max(),
                 sigma2=sig.max(), ric=ric.max(), light=(es + en).max(), twist=(.5 * tt / (sig + 2 * (es + en))).max(), area=I.area(Y),
                 length=ds.sum() * math.pi / I.n, Q=Qt, J=Jt, J_terms=Js, th_ric=I.Th[int(ric.argmax())],
                 pole=[(K - Ln[0]), vn[0] / 2, Ln[0] - vn[0] / 2], mid=[(K - Ln[j]), vn[j] / 2, Ln[j] - vn[j] / 2], K=K, E=E, th_mid=I.Th[j], ric_mid=ric[j])
        return {k: ([float(t) for t in z] if isinstance(z, list) else float(z)) for k, z in x.items()}


class Run:
    """Classical fourth-order steps, limited by an error estimate and by the shortest wave on the grid."""
    def __init__(R, I, tol=1e-9, remap=True, cfl=1.8, logs=.1, waves=.1, smooth=.06, modes=.1, every=10):
        R.I, R.Y, R.tol, R.remap, R.cfl = I, I.y, tol, remap, cfl
        R.logs, R.waves, R.smooth, R.modes, R.every = logs, waves, smooth, modes, every
        R.h, R.steps, R.maps, R.last, R.failed = 1e-3, 0, 0, 0, False

    def finer(R, n):
        """the same slice on n points"""
        I, B0 = R.I, R.I.B
        B = Basis(n)
        R.Y = np.array([B0.at(PAR[k], B.s) @ R.Y[i] for i, k in enumerate(FIELDS)])
        Th = B.s + B0.at('OO', B.s) @ (I.Th - B0.s)
        I.n, I.B, I.pre = n, B, None
        I.setmap(Th)

    def scales(R, d, Y):
        I = R.I
        E, K, sh, iM2, es, en, tt, tn, sig = I.parts(d, Y)
        r, s = np.sqrt(E + sig + 2 * (es + en) + tn), np.ones(Y.shape)
        s[3], s[4], s[5], s[10], s[11] = 1 / I.Ts, r, r, r, r
        for j, pw in ((6, 2), (7, 1), (8, 1), (9, 1)):
            s[j] = np.minimum(r / I.sn**pw, abs(Y[j]).max() + 1e-300)
        for j in range(6, 12):
            if abs(Y[j]).max() < 1e-12 * r.max():                                  # absent field: only round-off
                s[j] = 1.
        return s

    def go(R, mode, t0, t1, call=None):
        """mode 'phase': t = phase minus an integer;  'late': integer minus phase = exp(-t);  'gr': t = phi, no wall."""
        I, c = R.I, math.pi / R.I.w if R.I.w else 1.
        at = {'gr': lambda t: (t, 1.), 'phase': lambda t: (t, c), 'late': lambda t: (-math.exp(-t), c * math.exp(-t))}[mode]

        def rate(t, Y):
            d, j = at(t)
            return j * I.rhs(d, Y)
        t, Y = t0, R.Y
        R.d = at(t)[0]
        k1 = rate(t, Y)
        while t < t1 - 1e-14 * max(1, abs(t1)):
            cap = R.cfl / (2 * I.n * (I.N * np.exp(-Y[2]) / I.Ts).max() * at(t)[1])
            h = min(R.h, cap, t1 - t)
            k2 = rate(t + h / 2, Y + h / 2 * k1)
            k3 = rate(t + h / 2, Y + h / 2 * k2)
            k4 = rate(t + h, Y + h * k3)
            Yn = Y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
            k5 = rate(t + h, Yn)
            er = h / 10 * (k4 - k5)
            er = np.array([I.B.G[PAR[k]] @ er[j] for j, k in enumerate(FIELDS)])
            e = np.sqrt(np.mean((er / R.scales(at(t + h)[0], Yn))**2, axis=1)).max() / R.tol
            if not np.isfinite(e):
                R.h = h / 4
            elif e > 1:
                R.h = h * max(.2, .9 * e**-.25)
            else:
                t += h
                R.steps += 1
                Y = R.Y = np.array([I.B.F[PAR[k]] @ Yn[j] for j, k in enumerate(FIELDS)])
                if h >= R.h or e > .1:
                    R.h = h * min(3, .9 * max(e, 1e-10)**-.25)
                R.d = at(t)[0]
                if R.remap and R.steps - R.last >= R.every:
                    if R.adapt():
                        Y = R.Y
                    R.last = R.steps
                k1 = rate(t, Y)
                if call and call(R, R.d):
                    return False
            if R.h < 1e-13 * max(1, abs(t)):
                R.failed = True
                return False
        return True

    def adapt(R):
        """moves the points towards places where the logarithms of the metric and the frame fields change fastest"""
        I, Y = R.I, R.Y
        B, n, s = I.B, I.n, I.B.s
        E, K, sh, iM2, es, en, tt, tn, sig = I.parts(R.d, Y)
        q, c, sn, De = I.q, I.c, I.sn, B.D['EE']
        H = 1 / np.sqrt(E + sig + 2 * (es + en) + tn)
        logs = [Y[0], Y[1], Y[2], np.log(I.N), np.log(H)]
        waves = [Y[4] * H, Y[5] * H, q * c * Y[7] * H, c * q * Y[6] * H]
        if I.Q:
            waves += [c * Y[10] * H, Y[11] * H, q * Y[8] * H, c * q * Y[9] * H]
        w = np.sqrt(.3 + I.Ts**2 + R.logs * sum((De @ x)**2 for x in logs) + R.waves * sum((De @ x)**2 for x in waves))
        ker = np.exp(-(np.arange(n) / int(R.smooth * n))**2)
        w = np.maximum(B.B['EE'] @ (ker * (B.I['EE'] @ w)), .25 * w.mean())
        co = (B.I['EE'] @ w) * ker
        if (B.B['EE'] @ co).min() <= 0 or (w.max() < 1.3 * w.mean() and w.min() > .75 * w.mean()):
            return False
        k, x = np.arange(1, n), s.copy()
        for _ in range(60):                                                        # half way to equal shares
            S = 2 * k * x[:, None]
            dx = (x + .5 * (np.sin(S) @ (co[1:] / (2 * k))) / co[0] - s) / (1 + .5 * (np.cos(S) @ (co[1:] / co[0])))
            x = x - np.clip(dx, -.05, .05)
            if abs(dx).max() < 1e-14:
                break
        old, kk = B.I['OO'] @ (I.Th - s), 2 * np.arange(1, n + 1)
        co = (B.I['OO'] @ (x + np.sin(kk * x[:, None]) @ old - s)) * np.exp(-(np.arange(n) / (R.modes * n))**4)
        Th, Ts = s + B.B['OO'] @ co, 1 + np.cos(kk * s[:, None]) @ (kk * co)       # only the smooth part of the map is kept
        if Ts.min() < .05 * min(1, I.Ts.min() * 4) or np.any(np.diff(Th) <= 0) or Th[0] <= 0:
            return False
        for _ in range(60):
            dx = (x + np.sin(kk * x[:, None]) @ old - Th) / (1 + np.cos(kk * x[:, None]) @ (kk * old))
            x = np.clip(x - np.clip(dx, -.02, .02), 1e-9, math.pi / 2 - 1e-9)
            if abs(dx).max() < 1e-14:
                break
        if abs(dx).max() > 1e-11:
            return False
        P = {t: B.at(t, x) for t in ('EE', 'EO', 'OO')}
        R.Y = np.array([P[PAR[k]] @ Y[j] for j, k in enumerate(FIELDS)])
        I.setmap(Th)
        R.maps += 1
        return True
