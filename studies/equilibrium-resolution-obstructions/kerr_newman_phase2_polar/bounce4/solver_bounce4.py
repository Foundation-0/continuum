"""Kerr-Newman CMC clock-wall experiment. Python 3, standard library, and a C++17 CPU kernel."""

import argparse
import cmath
import hashlib
import json
import math
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASES = {"A": (0.9, 0.1, 30), "B": (0.5, 0.5, 100), "C": (0.2, 0.9, 100), "D": (0.0, 0.9, 100)}


def legendre(x, n):
    p, d = [1.0, x], [0.0, 1.0]
    for i in range(2, n + 1):
        p.append(((2 * i - 1) * x * p[-1] - (i - 1) * p[-2]) / i)
        d.append(((2 * i - 1) * (p[-2] + x * d[-1]) - (i - 1) * d[-2]) / i)
    return p, d


def gauss(n):
    for j in range(n):
        x = math.cos(math.pi * (j + 0.75) / (n + 0.5))
        for _ in range(12):
            p, d = legendre(x, n)
            dx = p[-1] / d[-1]
            x -= dx
            if abs(dx) < 2e-16:
                break
        yield x, 2 / ((1 - x * x) * legendre(x, n)[1][-1] ** 2)


def solve(A, b):
    for i in range(len(A)):
        j = max(range(i, len(A)), key=lambda j: abs(A[j][i]))
        A[i], A[j] = A[j], A[i]
        b[i], b[j] = b[j], b[i]
        piv = A[i][i]
        A[i] = [v / piv for v in A[i]]
        b[i] /= piv
        for j in range(len(A)):
            if i != j:
                fac = A[j][i]
                b[j] -= fac * b[i]
                A[j] = [u - fac * v for u, v in zip(A[j], A[i])]
    return b


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def maximal(Q, a, modes=16):
    """Stationary point of the volume functional on the even Legendre subspace, as in PR 102."""
    nodes = []
    for x, weight in gauss(96):
        p, d = legendre(x, 2 * modes - 2)
        nodes.append((x, weight, p[::2], d[::2]))

    def residual(v):
        res = [0.0] * modes
        for c, weight, P, D in nodes:
            q = 1 - c * c
            r, dr = dot(P, v), dot(D, v)
            sig = r * r + a * a * c * c
            g = 2 * r - r * r - a * a - Q * Q - q * dr * dr
            factor = weight * cmath.sqrt(sig / g)
            t = r * g / sig + 1 - r
            for k in range(modes):
                res[k] += factor * (P[k] * t - D[k] * q * dr)
        return res

    k = [max(1.05, (3 + math.sqrt(9 - 8 * Q * Q)) / 4 - a * a / 3)] + [0.0] * (modes - 1)
    for _ in range(32):
        b = [-z.real for z in residual(k)]
        if max(map(abs, b)) < 2e-14:
            return k
        cols = []
        for i in range(modes):
            v = k.copy()
            v[i] += 1j * 1e-28
            cols.append([z.imag / 1e-28 for z in residual(v)])
        dk = solve(list(map(list, zip(*cols))), b)
        k = [x + y for x, y in zip(k, dk)]
    raise ArithmeticError("Maximal slice failed")


def initial(case, n, path):
    """Form the orthonormal components by complex directional differentiation of exact KN fields."""
    Q, a, _ = CASES[case]
    k = maximal(Q, a)

    def potentials(r, c, q):
        sig, delta = r * r + a * a * c * c, 2 * r - r * r - a * a - Q * Q
        top = (r * r + a * a) ** 2 + delta * a * a * q
        return (
            0.5 * cmath.log(delta * sig / top),
            0.5 * cmath.log(top / sig),
            -a * (2 * r - Q * Q) / top,
            Q * r / sig,
            -Q * a * r * q / sig,
        )

    rows = []
    for i in range(n):
        angle = math.pi * (i + 0.5) / (2 * n)
        c, st = math.cos(angle), math.sin(angle)
        q = st * st
        P, D = legendre(c, 2 * len(k) - 2)
        r, dr = dot(P[::2], k), dot(D[::2], k)
        sig, delta = r * r + a * a * c * c, 2 * r - r * r - a * a - Q * Q
        mu = math.sqrt(sig * (delta - q * dr * dr))
        z, v, om, _, _ = (x.real for x in potentials(r, c, q))
        R, alpha = st * math.exp(v), math.exp(z)
        M = mu * st / (R * alpha)

        def derivative(nr, nc, r=r, c=c, q=q):
            e = 1e-28j
            return [t.imag / e.imag for t in potentials(r + nr * e, c + nc * e, q - 2 * c * nc * e)]

        nc = -q * dr / mu
        sz, sp, no, nz, na = derivative(-delta / mu, nc)
        _, _, do, dz, da = derivative(dr, 1.0)
        rows.append(
            (
                math.log(M),
                v,
                z,
                sp - c * nc / q,
                sz,
                R * no / alpha,
                -st * R * do / M / alpha,
                -na / R,
                -st * (dz - om * da) / M / alpha,
                st * da / M / R,
                (nz - om * na) / alpha,
            )
        )
    path.write_text("".join(" ".join(map(repr, row)) + "\n" for row in zip(*rows)))


def rn(Q, Ec, speed=1, peaks=4):
    """Dimensionless R=r/w. Evolve signed shear until the first trough, then eliminate it."""
    w = math.sqrt(2 / (3 * Ec))
    q = Q / w
    r0 = (3 + math.sqrt(9 - 8 * Q * Q)) / 4

    def geometry(l):
        e = math.exp(-2 * l)
        return e, q * q * e * e

    def first(x, l, v):
        e, b = geometry(l)
        s = math.sin(x)
        D = (2 * v * v + s * s) / 3 + b
        return ((v - s * math.cos(x)) / (3 * D), (s * math.cos(x) * v - e + 2 * b) / D)

    l = math.log(r0 / w)
    e, b = geometry(l)
    v = -math.sqrt(3 * (e - b))
    n = 16384 * speed
    h = math.pi / n
    for i in range(n):
        x = i * h
        a, c = first(x, l, v)
        p, d = first(x + h / 2, l + a * h / 2, v + c * h / 2)
        t, f = first(x + h / 2, l + p * h / 2, v + d * h / 2)
        u, g = first(x + h, l + t * h, v + f * h)
        l += h * (a + 2 * p + 2 * t + u) / 6
        v += h * (c + 2 * d + 2 * f + g) / 6
    e, b = geometry(l)
    if v <= 0 or not e > b or abs(v * v / (3 * (e - b)) - 1) > 1e-6:
        raise ValueError("First trough not on expanding branch")
    ans = {
        "first_trough": w * math.exp(l),
        "v": v,
        "relative_energy_defect": abs(v * v / (3 * (e - b)) - 1),
        "peaks": [],
    }

    def half(l, sign):
        # x-x_trough = sign*pi/2 exp(-t), t=0 at peak. Stop below the rounded tail.
        a, b = 0.0, 3 * max(1, l) + 46
        if sign > 0:
            a, b = b, a
        n = int(abs(b - a) * 200 * speed) + 1
        h = (b - a) / n

        def velocity(t, l):
            x = sign * (math.pi / 2) * math.exp(-t)
            s = math.sin(x)
            e, b = geometry(l)
            g = math.sqrt(s * s + 3 * (e - b))
            return -x * (g - s * math.cos(x)) / (3 * (s * s + 2 * e - b))

        for i in range(n):
            t = a + i * h
            p = velocity(t, l)
            d = velocity(t + h / 2, l + p * h / 2)
            f = velocity(t + h / 2, l + d * h / 2)
            g = velocity(t + h, l + f * h)
            l += h * (p + 2 * d + 2 * f + g) / 6
        return l

    for k in range(2, peaks + 1):
        l = half(l, 1)
        r = w * math.exp(l)
        ans["peaks"].append([k, r, math.sqrt(2) / (r * r * Ec), Q * Q / (r**4 * Ec)])
        if k < peaks:
            l = half(l, -1)
            ans["peaks"][-1].append(w * math.exp(l))
    return ans


# The optional probe logs the unmodified peer follow() loop. It requires
# NumPy and the peer source checkout. Neither is needed for the CMC runs.
PROBE = r"""import sys,math,json,os

sys.path.insert(0,sys.argv[1])
import verify_third_bounce as peer
import numpy as np
c, n=sys.argv[2][0],int(sys.argv[2][1:])
base=peer.Third.measure
def measure(I):
    m=base(I)
    d=-I.phi*I.rate/np.pi
    if 0 < d <= .000101 and abs(math.log10(d)-round(math.log10(d)))<1e-9:
        g=I.g
        la,X,sn,sp,mu,Pz,w,h,S,G,pp=I.old(I.y)
        N,s2,tw,en,ep,bn,bp,a2,eta,dt=I.lapse(I.old(I.y),I.phi)
        L=mu*g.J1/np.sqrt(dt)
        E,K,rho,dla,dX=I.E(I.phi),I.K(I.phi),en+ep+bn+bp,g.De@la,g.De@X
        deta=np.exp(X)*(g.q*dX-2*g.x)
        dd=a2*(deta+2*eta*dla)
        R=-(g.Do@dd-dd*(g.De@mu)/mu-a2*dla*deta)/mu**2-eta**2*w*w/(2*mu**2)
        ih=abs(R+E-s2-2*rho).argmax()
        it=s2.argmax()
        dv=(N/L+abs(I.b)/g.J1)/g.h
        vt=2*np.max(N*(np.sqrt(s2+rho)+abs(K)+np.sqrt(E)))+I.rate
        print(json.dumps(dict(d=d,steps=I.i,ham=m['ham'],Q_error=m['flux'],C=m['C'],H_from_axis=int(n-1-ih),S_from_axis=int(n-1-it),
               M_pole=L[-1],cell=L[-1]*g.h,scale=1/np.sqrt((s2+rho).max()),
               grad_m=np.max(np.abs(np.diff(np.log(L)))),Nmax=N.max(),time=vt,space=dv.max(),nominal_rel_step=.9/(vt+dv.max())/abs(I.phi))),flush=True)
        if (c,n) in (("B",800),("C",1120)) and d<1.01e-10:
            raise SystemExit(0)  # deliberately truncated profiles
    return m
peer.Third.measure=measure
ret=peer.follow((*peer.CASES[1 if c=='B' else 2],n,.9))
print(json.dumps(dict(status=ret[2],d=-ret[3])))
"""


def probes(directory):
    import sys

    if (
        hashlib.sha256((directory / "verify_third_bounce.py").read_bytes()).hexdigest()
        != "68e4a0d39797c6bbde7b8ee449306df4116cd077d6fd8ddde711cbb5bcb63ead"
    ):
        raise ValueError("Expected verify_third_bounce.py at d5c6033c")

    def one(label):
        output = subprocess.check_output(
            [sys.executable, "-I", "-B", "-c", PROBE, str(directory), label], text=True
        )
        return [json.loads(row) for row in output.splitlines()]

    return {label: one(label) for label in ("C800", "C1120", "B800")}


ENGINE = r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
const double pi = M_PI;
static int n;
static double h, ec, w;
using V = vector<double>;
// m=log M, r=log(R/sin x), z=log alpha. p and s are shears.
// t,b are temporal and spatial frame twist. a,y,u,f are Maxwell fields.
// I1..3 and K1..3 are transported T3 and T7 data.
enum { m, r, z, p, s, t, b, a, y, u, f, I1, I2, I3, K1, K2, K3, NV };
static int num = 11;
using State = array<V, NV>;
static int pole[] = {1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1};
static int eq[] = {1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1};
static V sn, cs, co;
#define each for (int i = 0; i < n; i++)
#define field for (int j = 0; j < num; j++)
inline double sq(double v) { return v * v; }
inline double get(const V &v, int i, int l, int d) {
    return i < 0 ? l * v[-1 - i] : i >= n ? d * v[2 * n - 1 - i] : v[i];
}
static constexpr double c1[] = {0, 6. / 7, -15. / 56, 5. / 63, -1. / 56, 1. / 385, -1. / 5544};
static constexpr double l1[] = {0, .8, -.2, 4. / 105, -1. / 280};
static constexpr double c2[] = {-205. / 72, 1.6, -.2, 8. / 315, -1. / 560};
static V D(const V &v, int l = 1, int d = 1) {
    V o(n);
    for (int i = 6; i < n - 6; i++) {
        double g = 0;
        for (int k = 6; k; k--)
            g += c1[k] * (v[i + k] - v[i - k]);
        o[i] = g / h;
    }
    for (int j = 0; j < 12; j++) {
        int i = j < 6 ? j : n - 12 + j;
        double g = 0;
        for (int k = 6; k; k--)
            g += c1[k] * (get(v, i + k, l, d) - get(v, i - k, l, d));
        o[i] = g / h;
    }
    return o;
}
static double tip(const V &v) { return (1225 * v[0] - 245 * v[1] + 49 * v[2] - 5 * v[3]) / 1024; }
static double integral(const V &v) {
    long double e = 0;
    each e += v[i];
    e += (-0.11548823143936263) * v[0];
    e += (0.013989731258204565) * v[1];
    e += (-0.0023590503794768116) * v[2];
    e += (0.0003101666798973114) * v[3];
    e += (-2.1134503386836285e-05) * v[4];
    return h * e;
}
double maxabs(const V &v) {
    double g = 0;
    each g = max(g, abs(v[i]));
    return g;
}
static State init(const char *path) {
    // The eleven regular frame fields, pole first, from the maximal slice.
    FILE *fp = fopen(path, "r");
    if (!fp)
        exit(3);
    State X;
    for (auto &v : X)
        v.resize(n);
    field each if (fscanf(fp, "%lf", &X[j][i]) != 1) exit(2);
    fclose(fp);
    return X;
}
// Eighth-order even-extension BVP
static V lapse(const V &g, const V &iM, const V &pot) {
    static vector<array<double, 9>> A;
    A.resize(n);
    V v(n);
    each {
        double d = h * g[i], k = sq(h / iM[i]);
        v[i] = k;
        auto &e = A[i];
        e[4] = k * pot[i] - c2[0];
        for (int j = 1; j <= 4; j++) {
            e[4 + j] = -c2[j] - d * l1[j];
            e[4 - j] = -c2[j] + d * l1[j];
        }
        if (i < 4)
            for (int j = -4; j < -i; j++)
                e[4 - 2 * i - 1 - j] += e[4 + j];
        if (i >= n - 4)
            for (int j = n - i; j <= 4; j++)
                e[4 + 2 * (n - i) - 1 - j] += e[4 + j];
    }
    each {
        auto &row = A[i];
        double inv = 1 / row[4];
        for (int j = 1; j <= 4; j++)
            row[4 + j] *= inv;
        v[i] *= inv;
        for (int k = 1; k <= 4 && k + i < n; k++) {
            auto &q = A[i + k];
            double mul = q[4 - k];
            for (int j = 1; j <= 4; j++)
                q[4 + j - k] -= mul * row[4 + j];
            v[i + k] -= mul * v[i];
        }
    }
    for (int i = n - 1; i >= 0; i--)
        for (int k = 1; k <= 4 && k + i < n; k++)
            v[i] -= A[i][4 + k] * v[i + k];
    return v;
}
double basis(int, double, bool);
struct Obs {
    double mabs, terms, energy, s2, ric, light, share, area, ham, mom, hpt, mpt, own, owng, Q, J, absQ,
        absJ, W, C, Nmax, Np, ds, fast, maxdr;
};
struct Step {
    V N, pot, iM;
    double fast, local;
    Obs o;
};
// M in this routine is inverse meridional scale. G/sin and H/sin
// differentiate log R and log(R alpha) in the grid coordinate.
static Step rhs(const State &X, double d, State &out, bool measure) {
    const double K = -sin(2 * pi * d) / (2 * w), E = ec * sq(sin(pi * d)), sh = E / ec;
    V M(n), pot(n), g(n), G(n), H(n), Rho(n), Sig(n);
    State dX;
    for (int j = 0; j < 11; j++)
        dX[j] = D(X[j], pole[j], eq[j]);
    each {
        M[i] = exp(-X[m][i]);
        G[i] = cs[i] + sn[i] * dX[r][i];
        H[i] = G[i] + sn[i] * dX[z][i];
        g[i] = H[i] / sn[i] - dX[m][i];
        Sig[i] = sq(X[p][i]) + sq(X[s][i]) + sq(X[p][i] + X[s][i]) + .5 * sq(X[t][i]);
        Rho[i] = sq(X[a][i]) + sq(X[y][i]) + sq(X[f][i]) + sq(X[u][i]);
        pot[i] = Sig[i] + Rho[i] + E * .5;
    }
    V N = lapse(g, M, pot), dn = D(N), dG = D(G, 1, -1), dH = D(H, 1, -1);
    double fast = 0, local = 0;
    Obs o = {};
    double big = 0, ow = 0, phi = 0;
    V A, Q, J, W, wave;
    if (measure) {
        A.resize(n);
        Q.resize(n);
        J.resize(n);
        W.resize(n);
        wave.resize(n);
    }
    field out[j].resize(n);
    each {
        const double P = X[p][i] + K / 3, S = X[s][i] + K / 3, L = S + P, Vv = K - L, T = X[t][i],
                     B = X[b][i], A1 = X[a][i], Y = X[y][i], U = X[u][i], F = X[f][i], l = N[i],
                     il = 1 / l, im = M[i], H1 = H[i] / sn[i], G1 = G[i] / sn[i], Z1 = dX[z][i],
                     vP = im * im * (dG[i] + G[i] * (g[i] - co[i])) / sn[i],
                     vL = im * im * (dH[i] + H[i] * (g[i] - co[i])) / sn[i], n1 = dn[i] * il,
                     wall = sh * (2. / 3 - l * .5 * E) - (-1 + 2 * sh) / 3,
                     cen = .5 * (T * T - B * B) + sq(U) + sq(F) - sq(A1) - sq(Y);
        out[m][i] = l * Vv;
        out[r][i] = l * P;
        out[z][i] = l * S;
        out[p][i] = l * (-K * P + vP + sq(im) * G1 * n1 + cen) + wall;
        out[s][i] = l * (-K * S + vL - vP + sq(im) * Z1 * n1 - cen) + wall;
        out[b][i] = l * (-(K - 2 * P) * B + im * (dX[t][i] + (n1 + Z1 - G1) * T));
        out[t][i] = l * (-(2 * P + Vv) * T + im * (dX[b][i] + (n1 + 2 * G1) * B) - 4 * (U * Y - A1 * F));
        out[a][i] = l * (-(K - P) * A1 + im * (dX[u][i] + U * (n1 + Z1)) - T * F + B * Y);
        out[y][i] = l * (-(K - P) * Y + im * (dX[f][i] + F * (n1 + Z1)) + T * U - B * A1);
        out[u][i] = l * (-(P + Vv) * U + im * (dX[a][i] + A1 * (n1 + G1)));
        out[f][i] = l * (-(P + Vv) * F + im * (dX[y][i] + Y * (n1 + G1)));
        if (num > 11) {
            out[I1][i] = l * Vv;
            out[I2][i] = l * P;
            out[I3][i] = l * S;
            out[K1][i] = out[K2][i] = out[K3][i] = 0;
        }
        local = max(local, l * sqrt(pot[i] + B * B + E));
        fast = max(fast, l * im / h);
        if (measure) {
            double Rp = -vP + .5 * B * B, Rs = -vL - Rp,
                   R3 = -2 * vL + 2 * im * im * G1 * Z1 - .5 * B * B, Rv = R3 + vL,
                   Rt = -.5 * im * (dX[b][i] + 2 * G1 * B),
                   ric = sqrt(sq(Rp) + sq(Rs) + sq(Rv) + 2 * sq(Rt)),
                   hh = abs(R3 + E - Sig[i] - 2 * Rho[i]), size = abs(R3) + E + Sig[i] + 2 * Rho[i],
                   terms[] = {-im * (dX[p][i] + dX[s][i]),
                              im * (Vv - P) * G1,
                              im * (Vv - S) * Z1,
                              -.5 * T * B,
                              -2 * A1 * U,
                              -2 * Y * F},
                   mm = 0, mt = 0;
            for (double val : terms) {
                mm += val;
                mt += abs(val);
            }
            mm = abs(mm);
            o.s2 = max(o.s2, Sig[i]);
            o.ric = max(o.ric, ric);
            o.light = max(o.light, Rho[i]);
            o.share = max(o.share, .5 * sq(T) / (Sig[i] + 2 * Rho[i]));
            o.ham = max(o.ham, hh);
            o.mom = max(o.mom, mm);
            big = max(big, size);
            ow = max(ow, mt);
            o.hpt = max(o.hpt, hh / size);
            o.mpt = max(o.mpt, mm / size);
            o.own = max(o.own, mm / mt);
            double R = exp(X[r][i]) * sn[i];
            A[i] = R / im;
            W[i] = R * exp(X[z][i]);
            wave[i] = W[i] * L / im;
            Q[i] = A[i] * F;
            J[i] = A[i] * U;
            o.absQ += h * abs(Q[i]);
            o.ds += h / im;
            o.maxdr = max(o.maxdr, h * max(abs(dX[m][i]), max(abs(dX[r][i]), abs(dX[z][i]))));
        }
    }
    if (measure) {
        o.mabs = o.mom;
        o.terms = ow;
        o.energy = big;
        o.owng = ow ? o.mom / ow : 0;
        o.ham /= big;
        o.mom /= big;
        o.area = integral(A);
        o.Q = integral(Q);
        V jv(n);
        for (int k = -8; k <= 8; k++) {
            double a1 = basis(k, -.5, true);
            each {
                double val = get(J, i + k, -1, -1);
                jv[i] -= h * a1 * val;
            }
        }
        V dj(n);
        for (int k = -8; k <= 8; k++) {
            double v = basis(k, .5, true) - basis(k, -.5, true);
            each dj[i] += v * h * get(J, i + k, -1, -1);
        }
        each {
            double t0 = X[t][i] * A[i] * sn[i] * exp(X[r][i]) * .25, qv = (phi + jv[i]) * Q[i];
            J[i] = t0 - qv;
            phi += dj[i];
            o.absJ += h * (abs(t0) + abs(qv));
        }
        o.J = -integral(J);
        o.W = W.back();
        o.Nmax = maxabs(N);
        o.Np = N[0];
        o.fast = fast;
        double val = 0;
        for (int i = n - 1; i >= 0; i--) {
            o.C = max(o.C, W[i] + abs(val + .5 * h * wave[i]));
            val += h * wave[i];
        }
    }
    return {move(N), move(pot), move(M), fast, local, o};
}
// Local polynomial interpolation, antiderivative and parity extensions.
constexpr int khalf = 8;
double poly[2 * khalf + 1][2 * khalf + 1];
void initpoly() {
    for (int j = -khalf; j <= khalf; j++) {
        auto v = poly[j + khalf];
        v[0] = 1;
        for (int l = -khalf; l <= khalf; l++)
            if (l != j) {
                for (int k = 2 * khalf; k >= 0; k--)
                    v[k] = ((k ? v[k - 1] : 0) - l * v[k]) / (j - l);
            }
    }
}
double basis(int j, double x, bool integ) {
    double v = 0;
    for (int k = 2 * khalf; k >= 0; k--)
        v = poly[j + khalf][k] / (integ ? k + 1 : 1) + x * v;
    return integ ? v * x : v;
}
static void smooth(V &v, double width) {
    double a = width * width;
    V q(n);
    each {
        double inv = 1 / (1 + a * (i > 0) + a * (i + 1 < n) - (i ? a * a * q[i - 1] : 0));
        q[i] = inv;
        v[i] = (v[i] + (i ? a * v[i - 1] : 0)) * inv;
    }
    for (int i = n - 2; i >= 0; i--)
        v[i] += a * q[i] * v[i + 1];
}
static double param(const char *key, double def) { return getenv(key) ? atof(getenv(key)) : def; }
double adapt = .32, sm = 6;
// Smooth the logarithm of the resolution monitor. Equidistribute
// the relaxed density, transform the metric Jacobian and unwrap the
// circumference before changing angles. Other quantities are scalars.
void regrid(State &X, const Step &B) {
    V wgt(n), ln(n), A(n), dg = D(X[r]), dz = D(X[z]);
    each {
        ln[i] = log(B.N[i]);
        A[i] = sqrt(B.pot[i] + sq(X[b][i]));
    }
    V dn = D(ln);
    double l = 0, t0 = 1 / maxabs(A);
    double floor = param("FLOOR", .13);
    each {
        double M = 1 / B.iM[i], R = sn[i] * exp(X[r][i]), bend = (co[i] + dg[i]) * R / M;
        l += .5 * M * h;
        double g = co[i] + dg[i];
        double cut = (1 - bend * bend);
        double dl = M / hypot(l, t0);
        wgt[i] = sq(dz[i]) + .5 * sq(dn[i]) + sq(dl * .7) + sq(g * cut / hypot(cut, 1.)) +
                 .15 * sq(M / B.N[i] * sqrt(B.N[i])) / (1 + sq(M / B.N[i] * sqrt(B.N[i]) / 70));
        A[i] = sqrt(sq(A[i]) + (sq(dz[i]) + sq(g) + sq(dl)) / sq(M));
        l += .5 * M * h;
    }
    for (int j = p; j <= f; j++) {
        auto dv = D(X[j], pole[j], eq[j]);
        each wgt[i] += sq(1.0 * dv[i] / A[i]);
    }
    double sum = 0;
    each {
        wgt[i] = sqrt(wgt[i]);
        sum += wgt[i];
    }
    sum = max(sum / n, 1.);
    each wgt[i] = log(hypot(wgt[i] / sum, floor));
    for (int k = 0; k < 3; k++)
        smooth(wgt, sm);
    V opt = X[m];
    each opt[i] -= wgt[i];
    V target = opt;
    for (int k = 0; k < 3; k++)
        smooth(target, sm);
    each wgt[i] += .75 * (opt[i] - target[i]);
    sum = 0;
    each {
        wgt[i] = exp(adapt * wgt[i]);
        sum += wgt[i];
    }
    V cell(n + 1, 0), mid(n);
    double av = 0;
    for (int j = -khalf; j <= khalf; j++) {
        double a1 = basis(j, -.5, true), a2 = basis(j, .5, true);
        each {
            double v = get(wgt, i + j, 1, 1);
            mid[i] -= a1 * v;
            cell[i + 1] += (a2 - a1) * v;
        }
    }
    each {
        mid[i] += cell[i];
        cell[i + 1] += cell[i];
    }
    av = cell[n] / n;
    State Z;
    field Z[j].resize(n);
    int q = 0;
    each {
        double target = (i + .5) * av;
        while (q < n - 1 && target > cell[q + 1])
            q++;
        double dx = (target - mid[q]) / wgt[q], v = 0;
        for (int it = 0; it < 3; it++) {
            double f0 = mid[q] - target;
            v = 0;
            for (int j = -khalf; j <= khalf; j++) {
                double val = get(wgt, q + j, 1, 1);
                v += basis(j, dx, false) * val;
                f0 += basis(j, dx, true) * val;
            }
            dx -= f0 / v;
        }
        for (int k = -khalf; k <= khalf; k++) {
            double c = basis(k, dx, false);
            field Z[j][i] += c * get(X[j], q + k, pole[j], eq[j]);
        }
        Z[m][i] += log(av / v);
        Z[r][i] += log(sin((q + .5 + dx) * h) / sn[i]);
    }
    field X[j].swap(Z[j]);
}
static int steps = 0;
static double cfl, cap, diss;
// Sixteenth difference damping and even-extension regularity at the axis.
void correct(State &X) {
    static const double filt[] = {-12870., 11440., -8008., 4368., -1820., 560., -120., 16., -1.};
    V q(n);
    field {
        V &v = X[j];
        each {
            double k = 0;
            for (int l = 8; l >= 1; l--)
                k += filt[l] * (get(v, i + l, pole[j], eq[j]) + get(v, i - l, pole[j], eq[j]) - 2 * v[i]);
            q[i] = v[i] + diss / 65536 * k;
        }
        q.swap(v);
    }
    double cone = tip(X[m]) - tip(X[r]), ax = -tip(X[s]) * .5 - tip(X[p]), bz = tip(X[b]);
    for (int i = 0; i < 12; i++) {
        double bump = exp(-sq((i + .5) / 2));
        X[r][i] += cone * bump;
        X[p][i] += ax * bump;
        X[b][i] -= bz * bump;
    }
}
void report(const State &X, const Obs &o, double d) {
    printf("%.12g %d", d, steps);
    for (double v : {o.s2,
                     o.ric,
                     o.light,
                     o.share,
                     o.area,
                     o.ham,
                     o.mom,
                     o.hpt,
                     o.mpt,
                     o.Q,
                     o.absQ,
                     o.W,
                     o.C,
                     o.Nmax,
                     o.Np,
                     o.ds,
                     o.fast * abs(d) * pi / w,
                     o.maxdr,
                     o.owng,
                     o.own,
                     X[p][0],
                     X[s][0],
                     o.mabs,
                     o.terms,
                     o.energy,
                     o.J,
                     o.absJ})
        printf(" %.15g", v);
    puts("");
    fflush(stdout);
}
// Optional control. Restore both linear integrals sequentially by a
// minimum squared relative change with weight sin(x). Use the same
// quadrature as in rhs. Zeros of either component remain zeros.
static double worstF = 0, worstT = 0;
static int repairs = 0;
static void restore(State &X, double d, double Qtarget, double Jtarget) {
    State scratch;
    V g(n), v(n);
    Obs o = rhs(X, d, scratch, true).o;
    if (Qtarget != 0) {
        each {
            const double ar = exp(X[m][i] + X[r][i]);
            g[i] = ar * X[f][i];
            v[i] = sq(g[i]) * sn[i];
        }
        double fac = (Qtarget - o.Q) / integral(v);
        worstF = max(worstF, abs(fac) * maxabs(g));
        each X[f][i] *= 1 + fac * g[i];
        o = rhs(X, d, scratch, true).o;
    }
    each {
        g[i] = -.25 * sn[i] * exp(X[m][i] + 2 * X[r][i]) * X[t][i];
        v[i] = sq(g[i]) * sn[i];
    }
    const double fac = (Jtarget - o.J) / integral(v);
    worstT = max(worstT, abs(fac) * maxabs(g));
    each X[t][i] *= 1 + fac * g[i];
    repairs++;
}
int main(int argc, char **argv) {
    n = atoi(argv[2]);
    h = pi / 2 / n;
    ec = atof(argv[3]);
    w = sqrt(2. / (3 * ec));
    double d = -2;
    initpoly();
    each {
        sn.push_back(sin((i + .5) * h));
        cs.push_back(cos((i + .5) * h));
        co.push_back(cs[i] / sn[i]);
    }
    State X = init(argv[1]), tmp, k1, k2, k3, k4;
    field tmp[j].resize(n);
    cfl = param("CFL", 1.03);
    cap = param("CAP", .012);
    adapt = param("ADAPT", .35);
    sm = param("SM", 4.);
    diss = param("DISS", 1);
    vector<double> goals = {-1.5, -1., -.5, -.1, -.01, -.005, -.002};
    int mx = param("MX", 85);
    for (int i = 3; i <= mx; i++)
        goals.push_back(-pow(10., -i));
    goals.push_back(0);
    for (int i = mx; i >= 2; i--)
        goals.push_back(pow(10., -i));
    for (int i = 1; i <= 9; i++)
        goals.push_back(i / 10.);
    double since = 0;
    Step B = rhs(X, d, k1, true);
    report(X, B.o, d);
    if (adapt > 0)
        for (int i = 0; i < 6; i++) {
            regrid(X, B);
            B = rhs(X, d, k1, true);
        }
    V midweights(n);
    bool conserve = param("CONSERVE", 0) > 0;
    double qt = B.o.Q, jt = B.o.J;
    int origin = 2;
    double through = param("THROUGH", 2);
    if (through >= 3) {
        goals.push_back(-9);
        for (int i = 2; i <= mx; i++)
            goals.push_back(-pow(10., -i));
        goals.push_back(0);
        for (int i = mx; i >= 2; i--)
            goals.push_back(pow(10., -i));
        for (int i = 1; i <= 9; i++)
            goals.push_back(i / 10.);
    }
    for (double stop : goals) {
        if (stop == -9) {
            origin = 3;
            d = -.1;
            since = 0;
            puts("origin 3");
            continue;
        }
        const bool collect = origin == 2 && d >= 0, center = collect && d > .399 && d < .599;
        double topS = 0, topR = 0, topL = 0, minArea = 1e300, hmax = 0, mmax = 0, owng = 0, own = 0,
               hpt = 0, mpt = 0;
        auto sample = [&](const Obs &o) {
            topS = max(topS, o.s2);
            topR = max(topR, o.ric);
            topL = max(topL, o.light);
            minArea = min(minArea, o.area);
            hmax = max(hmax, o.ham);
            mmax = max(mmax, o.mom);
            own = max(own, o.own);
            owng = max(owng, o.owng);
            hpt = max(hpt, o.hpt);
            mpt = max(mpt, o.mpt);
        };
        if (stop <= d)
            continue;
        while (d < stop) {
            B = rhs(X, d, k1, collect && (center || steps % 3 == 0));
            if (collect && (center || steps % 3 == 0))
                sample(B.o);
            if (since > .13 && adapt > 0 && (origin == 2 ? d < 1e-3 : d < 1e-4)) {
                regrid(X, B);
                since = 0;
                if (conserve && origin == 2 && d < 0)
                    restore(X, d, qt, jt);
                B = rhs(X, d, k1, collect && (center || steps % 3 == 0));
                if (collect && (center || steps % 3 == 0))
                    sample(B.o);
            }
            double H = min((stop - d) * pi / w,
                           min(cfl / (B.fast + 2 * B.local + w), cap / (w + sqrt(maxabs(B.N)))));
            double dd = H * w / pi;
            if (*min_element(B.N.begin(), B.N.end()) <= 0 || !isfinite(dd) || dd <= 0 ||
                !isfinite(X[m][0]) || d + dd == d || steps > 2000000) {
                fprintf(stderr, "dead d=%.9g step=%d fast=%.9g\n", d, steps, B.fast);
                return 1;
            }
            auto add = [&](State &k, double dt) { field each tmp[j][i] = X[j][i] + dt * k[j][i]; };
            add(k1, H / 2);
            rhs(tmp, d + dd * .5, k2, false);
            add(k2, H / 2);
            rhs(tmp, d + dd * .5, k3, false);
            add(k3, H);
            rhs(tmp, d + dd, k4, false);
            field each X[j][i] += H / 6 * (k1[j][i] + 2 * k2[j][i] + 2 * k3[j][i] + k4[j][i]);
            correct(X);
            since += H * (w + sqrt(maxabs(B.N)));
            d = (dd >= (stop - d) * (1 - 1e-12)) ? stop : d + dd;
            steps++;
        }
        if (conserve && origin == 2 && d < 0) {
            restore(X, d, qt, jt);
            printf("repair %d %.15g %.15g\n", repairs, worstF, worstT);
        }
        B = rhs(X, d, k1, true);
        report(X, B.o, d);
        if (collect) {
            sample(B.o);
            printf("window");
            for (double v : {topS, topR, topL, minArea, hmax, mmax, owng, own, hpt, mpt})
                printf(" %.16g", v);
            puts("");
        }
        if (origin == 2 && abs(stop - .4) < 1e-9) {
            num = NV;
            for (int j = 11; j < num; j++)
                tmp[j].resize(n);
        }
        if (origin == 2 && stop == .5) {
            each {
                X[K1][i] = (-X[s][i] - X[p][i]) / sqrt(ec);
                X[K2][i] = X[p][i] / sqrt(ec);
                X[K3][i] = X[s][i] / sqrt(ec);
            }
            printf("T2 %.16g %.16g %.16g\n", X[K1][0], X[K2][0], X[K3][0]);
            each midweights[i] = exp(X[m][i] + X[r][i]) * sn[i];
        }
        if (origin == 2 && abs(stop - .6) < 1e-9) {
            double mx = 0, ok = 0, tot = 0, coef = sqrt(2. / 3) * log(tan(.3 * pi) / tan(.2 * pi));
            each {
                double err = 0;
                for (int j = 0; j < 3; j++)
                    err = max(err, abs(X[I1 + j][i] - coef * X[K1 + j][i]));
                mx = max(mx, err);
                tot += midweights[i];
                if (err <= .02)
                    ok += midweights[i];
            }
            printf("T37 %.16g %.16g %.16g %.16g %.16g\n", exp(X[I1][0]), exp(X[I2][0]), exp(X[I3][0]), mx,
                   ok / tot);
            num = 11;
        }
        fflush(stdout);
        if (origin == through && stop >= param("STOP", 1) * (param("STOP", 1) < 0 ? 1 + 1e-10 : 1))
            break;
    }
}
"""

# The native kernel streams samples at exact stops. The "window" rows report
# sampled extrema since the previous stop. Areas on rows exclude the 4*pi.
FIELDS = (
    "d steps sigma2 ric light twist area H M Hpoint Mpoint Q absQ W C Nmax Npole length "
    "space_cfl log_metric_increment self selfpoint sp0 sz0 Mabs own_terms energy_terms J absJ"
).split()
WINDOW = "sigma2 ric light area H M self selfpoint Hpoint Mpoint".split()
GRID = {
    "A": (400, 560, 800, 1120),
    "B": (1120, 1600),
    "C": (1600, 2240),
    "D": (1120, 1600),
    "B3": (560, 800, 1120),
    "C1": (800, 1120),
    "D1": (800, 1120),
    "C03": (800, 1120, 1600),
    "D03": (800, 1120, 1600),
}
CASES.update(
    B3=(0.5, 0.5, 3), C1=(0.2, 0.9, 1), D1=(0.0, 0.9, 1), C03=(0.2, 0.9, 0.3), D03=(0.0, 0.9, 0.3)
)
# origin, deepest integer offset exponent, requested end offset
LIMITS = dict(
    A=(3, 24, -1e-12),
    B=(2, 34, -1e-30),
    C=(2, 32, -1e-26),
    D=(2, 32, -1e-25),
    C03=(3, 32, 0.9),
    D03=(3, 32, 0.9),
)
CASES.update(A1=(0.9, 0.1, 1), E1=(0.2, 0.1, 1), G1=(0.2, 0.5, 1), L1=(0.2, 0.7, 1))
GRID.update(A1=(800, 1120), E1=(800, 1120), G1=(800, 1120, 1600), L1=(800, 1120))
LIMITS.update(A1=(3, 32, 0.9), E1=(3, 32, 0.9), G1=(3, 32, 0.9))
FLAGS = "-std=c++17 -O3 -march=native -ffast-math -fno-finite-math-only".split()


def mapping(keys, row):
    d = dict(zip(keys, map(float, row), strict=True))
    if not all(map(math.isfinite, d.values())):
        raise ArithmeticError("Non-finite output")
    return d


def parse(raw):
    origin = 2
    out = {"samples": [], "windows": []}
    for line in raw.splitlines():
        items = line.split()
        tag = items.pop(0)
        if tag == "origin":
            origin = int(items[0])
        elif tag == "repair":
            out.setdefault("repairs", []).append(
                mapping(["count", "max_relative_F", "max_relative_T"], items)
            )
        elif tag == "window":
            out["windows"].append(dict(end=out["samples"][-1]["d"], **mapping(WINDOW, items)))
        elif tag == "T2":
            out["T2"] = list(map(float, items))
        elif tag == "T37":
            v = list(map(float, items))
            out["T3"], out["T7"] = v[:3], v[3:]
        else:
            values = mapping(FIELDS, [tag] + items)
            values["steps"] = int(values["steps"])
            out["samples"].append(dict(origin=origin, **values))
    return out


def registered(run, ec):
    if "T7" not in run or not any(r["origin"] == 2 and r["d"] == 0.9 for r in run["samples"]):
        return None
    rows = {r["d"]: r for r in run["samples"] if r["origin"] == 2}
    all_windows = run["windows"]
    peak = [r for r in all_windows if 0.4 < r["end"] <= 0.6]
    tests = dict(
        T1=max(r["sigma2"] for r in peak) / ec,
        T2=run["T2"],
        T3=run["T3"],
        T4=rows[0.5]["twist"],
        T5=[max(r[k] for r in all_windows + [rows[0]]) / ec for k in WINDOW[:3]],
        T6=[
            4 * math.pi * min(r["area"] for r in all_windows + [rows[0]]),
            4 * math.pi * rows[-0.1]["area"],
        ],
        T7=run["T7"],
    )
    return dict(T=tests, constraints={k: max(r[k] for r in peak) for k in WINDOW[4:]})


def results(name, runs):
    out = {"parameters": CASES[name], "grids": runs}
    for run in runs.values():
        ec = CASES[name][2]
        run["third"] = registered(run, ec)
        pk = {r["origin"]: r for r in run["samples"] if r["d"] == 0.5}
        if 3 in pk:
            v = pk[3]
            x, y = v["sp0"] / math.sqrt(ec), v["sz0"] / math.sqrt(ec)
            run["fourth"] = dict(
                F1=v["sigma2"] / ec,
                F2=[-x - y, x, y],
                F3=v["area"] / pk[2]["area"],
                F4=v["twist"],
                F5=v["ric"] / ec,
                F6=v["light"] / ec,
            )
    if all(r["third"] for r in runs.values()) and len(runs) >= 2:
        a, b = [runs[i]["third"]["T"] for i in sorted(runs, key=int)[-2:]]

        def vec(v):
            return v if isinstance(v, list) else [v]

        out["relative"] = {
            key: [
                abs(x - y) / abs(y) if y else (0 if not x else None)
                for x, y in zip(vec(a[key]), vec(b[key]), strict=True)
            ]
            for key in b
        }
        if all("fourth" in r for r in runs.values()):
            a, b = [runs[i]["fourth"] for i in sorted(runs, key=int)[-2:]]
            out["fourth_relative"] = {
                key: [
                    abs(x - y) / abs(y) if y else (0 if not x else None)
                    for x, y in zip(vec(a[key]), vec(b[key]), strict=True)
                ]
                for key in b
            }
    return out


def native(folder):
    src = folder / "kernel.cpp"
    src.write_text(ENGINE)
    exe = folder / "kernel"
    subprocess.run(["g++", *FLAGS, str(src), "-o", str(exe)], check=True)
    return exe


def run_grid(exe, name, n, limits, cap=0.012, cfl=1.03, conserve=False):
    inp = exe.parent / f"{name}-{n}.txt"
    initial(name, n, inp)
    origin, mx, last = limits
    env = {
        "CONSERVE": str(int(conserve)),
        "PATH": os.environ.get("PATH", ""),
        "THROUGH": str(origin),
        "MX": str(mx),
        "STOP": str(last),
        "CFL": str(cfl),
        "CAP": str(cap),
    }
    cmd = [str(exe), str(inp), str(n), str(CASES[name][2])]
    raw = subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)
    if raw.returncode:
        raise ArithmeticError((name, n, raw.stderr, raw.stdout.splitlines()[-2:]))
    run = parse(raw.stdout)
    end = run["samples"][-1]
    if end["origin"] != origin or not math.isclose(end["d"], last, rel_tol=1e-9):
        raise ArithmeticError("Did not reach requested stop")
    return run


def spherical():
    return {key: [rn(q, ec, k) for k in (1, 2)] for key, (q, _, ec) in CASES.items() if key in "ABC"}


def bundle(workers, peer):
    """Regenerate primary data and auxiliary refinements. Optional peer sources are read-only."""

    def vec(v):
        return v if isinstance(v, list) else [v]

    def solve_set(exe, item):
        c, n, kind = item
        limits = LIMITS.get(c, (2, 32, 0.9))
        divide = 1
        if kind == "projected":
            limits = (2, 32, -1e-20 if c == "B" else -1e-17)
        if kind == "half":
            divide = 2
            if c in ("A1", "E1", "G1", "L1"):
                limits = (2, 32, 0.9)
        if kind in ("fine_half", "quarter"):
            divide = 2 if kind == "fine_half" else 4
            limits = (2, 24, 0.9)
        return run_grid(exe, c, n, limits, 0.012 / divide, 1.03 / divide, kind == "projected")

    jobs = []
    for c, ns in GRID.items():
        jobs.extend((c, n, "main") for n in ns)
        if c in ("B", "C", "D"):
            jobs.extend((c, n, "projected") for n in ns)
        else:
            jobs.append((c, 1120 if c in ("C03", "D03") else 800, "half"))
    for kind, ns in (("fine_half", (1120, 1600)), ("quarter", (560, 800))):
        jobs.extend(("A", n, kind) for n in ns)
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(workers) as pool:
        exe = native(Path(folder))
        tasks = {job: pool.submit(solve_set, exe, job) for job in jobs}

        def records(c, kind):
            return {str(n): job.result() for (k, n, t), job in tasks.items() if k == c and t == kind}

        cases = {}
        for c in GRID:
            v = cases[c] = results(c, records(c, "main"))
            if c in ("B", "C", "D"):
                v["projected"] = records(c, "projected")
                continue
            trials = results(c, records(c, "half"))["grids"]
            n, run = next(iter(trials.items()))
            a, b = run["third"]["T"], v["grids"][n]["third"]["T"]
            rel = {
                k: [
                    abs(x - y) / abs(y) if y else (0 if not x else None)
                    for x, y in zip(vec(a[k]), vec(b[k]), strict=True)
                ]
                for k in a
            }
            v["half"] = dict(n=int(n), run=run, relative=rel)
        for kind in ("fine_half", "quarter"):
            cases["A"][kind] = results("A", records("A", kind))
    data = {"cases": cases, "RN": spherical()}
    if peer:
        data["peer"] = probes(peer)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=list(CASES) + ["all", "RN", "probe", "bundle"])
    parser.add_argument("-n", "--grids", type=int, nargs="+")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--origin", type=int, choices=[2, 3])
    parser.add_argument("--last", type=float, help="signed offset at a stored stop, e.g. -1e-15 or 0.9")
    parser.add_argument("--mx", type=int, help="include both signs down to this power of ten")
    parser.add_argument("--cap", type=float, default=0.012)
    parser.add_argument("--cfl", type=float, default=1.03)
    parser.add_argument(
        "--conserve", action="store_true", help="project Q and J at negative phase-2 stops and remaps"
    )
    parser.add_argument("--peer", type=Path, help="read-only PR 102 study directory for probe")
    parser.add_argument("--output", type=Path)
    opts = parser.parse_args()
    if not (opts.cap > 0 and opts.cfl > 0 and opts.jobs > 0):
        parser.error("positive cap, cfl and job count required")
    if opts.case == "probe":
        if not opts.peer:
            parser.error("probe needs --peer")
        data = probes(opts.peer)
    elif opts.case == "bundle":
        data = bundle(opts.jobs, opts.peer)
    elif opts.case == "RN":
        data = spherical()
    else:
        cases = list(GRID) if opts.case == "all" else [opts.case]
        tasks = []
        for c in cases:
            origin, mx, end = LIMITS.get(c, (2, 32, 0.9))
            limits = (opts.origin or origin, opts.mx or mx, end if opts.last is None else opts.last)
            if not 3 <= limits[1] <= 135 or not -1 <= limits[2] <= 0.9:
                parser.error("check offset and --mx")
            for n in opts.grids or GRID[c]:
                if n < 32:
                    parser.error("grid too small")
                tasks.append((c, n, limits))
        with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(opts.jobs) as pool:
            exe = native(Path(folder))
            jobs = {
                (c, n): pool.submit(run_grid, exe, c, n, l, opts.cap, opts.cfl, opts.conserve)
                for c, n, l in tasks
            }
            data = {
                c: results(c, {str(n): jobs[c, n].result() for n in opts.grids or GRID[c]})
                for c in cases
            }
    txt = json.dumps(data, sort_keys=True, indent=1, allow_nan=False)
    if opts.output:
        opts.output.write_text(txt + "\n")
    else:
        print(txt)


if __name__ == "__main__":
    main()
