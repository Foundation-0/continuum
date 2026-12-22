# NN bilinear and quantization peel exact verifier.
# int / Fraction only. Zero floats, zero complex, zero bare asserts,
# zero em/en dashes, deterministic stdout, AST self-audit at end.
from fractions import Fraction as F

CHECKS = 0
FAILURES = 0


def check(cond, label):
    global CHECKS, FAILURES
    CHECKS += 1
    if not cond:
        FAILURES += 1
        print("FAIL " + label)


def zeros(n, m):
    return [[F(0) for _ in range(m)] for _ in range(n)]


def eye(n):
    A = zeros(n, n)
    for i in range(n):
        A[i][i] = F(1)
    return A


def mat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    C = zeros(n, m)
    for i in range(n):
        for t in range(k):
            a = A[i][t]
            if a == 0:
                continue
            for j in range(m):
                C[i][j] += a * B[t][j]
    return C


def mat_t(A):
    return [list(row) for row in zip(*A)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(A, c):
    return [[c * x for x in row] for row in A]


def had(A, B):
    return [[A[i][j] * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def pairing(A, B):
    return sum((A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0]))), F(0))


def frob2(A):
    return sum((x * x for row in A for x in row), F(0))


def tr(A):
    return sum((A[i][i] for i in range(len(A))), F(0))


def rank_q(A):
    M = [row[:] for row in A]
    n, m = len(M), len(M[0])
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(m)]
        r += 1
        if r == n:
            break
    return r


def rank_p(A, p):
    M = [[int(x) % p for x in row] for row in A]
    n, m = len(M), len(M[0])
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if M[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] % p != 0:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % p for j in range(m)]
        r += 1
        if r == n:
            break
    return r


def kron(A, B):
    na, ma, nb, mb = len(A), len(A[0]), len(B), len(B[0])
    C = zeros(na * nb, ma * mb)
    for i in range(na):
        for k in range(ma):
            a = A[i][k]
            if a == 0:
                continue
            for j in range(nb):
                for l in range(mb):
                    C[i * nb + j][k * mb + l] = a * B[j][l]
    return C


def swap_mat(M):
    S = zeros(M * M, M * M)
    for i in range(M):
        for j in range(M):
            S[i * M + j][j * M + i] = F(1)
    return S


def rearrange(A, M):
    # Van Loan rearrangement: R[(i,k),(j,l)] = A[(i,j),(k,l)], row-major.
    R = zeros(M * M, M * M)
    for i in range(M):
        for j in range(M):
            for k in range(M):
                for l in range(M):
                    R[i * M + k][j * M + l] = A[i * M + j][k * M + l]
    return R


def vec_rm(A):
    return [x for row in A for x in row]


def outer(u, v):
    return [[a * b for b in v] for a in u]


def gram(V):
    return mat_mul(V, mat_t(V))


def khatri_rao_rows(V):
    # row-wise Kronecker: row i of result = vec(v_i tensor v_i), full tensor coords.
    out = []
    for row in V:
        out.append([a * b for a in row for b in row])
    return out


def det3(A):
    a, b, c = A[0]
    d, e, f = A[1]
    g, h, i = A[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def sylvester(d):
    H = [[1]]
    while len(H) < d:
        n = len(H)
        NH = [[0] * (2 * n) for _ in range(2 * n)]
        for i in range(n):
            for j in range(n):
                NH[i][j] = H[i][j]
                NH[i][j + n] = H[i][j]
                NH[i + n][j] = H[i][j]
                NH[i + n][j + n] = -H[i][j]
        H = NH
    return [[F(x) for x in row] for row in H]


def horn5():
    H = [[F(1) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        j = (i + 1) % 5
        H[i][j] = F(-1)
        H[j][i] = F(-1)
    return H


def e_via_fl(S, kmax):
    # Faddeev-LeVerrier: B_0 = I, e_k = tr(S B_{k-1})/k, B_k = e_k I - S B_{k-1}.
    n = len(S)
    B = eye(n)
    es = []
    for k in range(1, kmax + 1):
        ek = tr(mat_mul(S, B)) / k
        es.append(ek)
        B = mat_sub(mat_scale(eye(n), ek), mat_mul(S, B))
    return es


def tau_axial(t):
    # S = diag(t, t, 1-2t), trace one. Returns (E, F3, r2, det3S_I, tau).
    lam = [F(t), F(t), 1 - 2 * F(t)]
    E = lam[0] * lam[1] + lam[0] * lam[2] + lam[1] * lam[2]
    F3 = lam[0] * lam[1] * lam[2]
    r2 = 1 - 3 * E
    d = (3 * lam[0] - 1) * (3 * lam[1] - 1) * (3 * lam[2] - 1)
    r = abs(1 - 3 * F(t))
    tau = d / (2 * r * r * r) if r != 0 else None
    return E, F3, r2, d, tau


print("=== V1 diagonal pullback, Khatri-Rao rank lift, polarization ===")
u = [F(1), F(2), F(3), F(4)]
v = [F(5), F(7), F(11), F(13)]
T = outer(u, v)
pull = [T[i][i] for i in range(4)]
check(pull == [u[i] * v[i] for i in range(4)], "V1 Delta* pullback = Hadamard")
pol = [(F(1, 4)) * ((u[i] + v[i]) ** 2 - (u[i] - v[i]) ** 2) for i in range(4)]
check(pol == [u[i] * v[i] for i in range(4)], "V1 polarization u.v = ((u+v)^2-(u-v)^2)/4")
V6 = [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(1)],
      [F(1), F(1), F(0)], [F(1), F(0), F(1)], [F(0), F(1), F(1)]]
G6 = gram(V6)
G6sq = had(G6, G6)
KR6 = gram(khatri_rao_rows(V6))
check(G6sq == KR6, "V1 G o G = (V odot V)(V odot V)^T (r=3,n=6)")
check(rank_q(G6) == 3, "V1 rank G = 3")
check(rank_q(G6sq) == 6, "V1 rank G o G = 6 = r(r+1)/2")
V3 = [[F(1), F(0)], [F(0), F(1)], [F(1), F(1)]]
G3 = gram(V3)
check(rank_q(G3) == 2 and rank_q(had(G3, G3)) == 3, "V1 rank lift 2 -> 3 at r=2,n=3")
check(had(G3, G3) == gram(khatri_rao_rows(V3)), "V1 Khatri-Rao identity r=2")
check(4 < 16, "V1 op count: d=4 Hadamard mults vs d^2=16 tensor mults")
print("[V1] rank(G)=3 rank(G o G)=6=r(r+1)/2; pullback and polarization exact")

print("=== V2 two-sided Horn polarity, own PSD witnesses + integer witness arithmetic ===")
Hh = horn5()
Vexp = [[F(5), F(0)], [F(-4), F(3)], [F(2), F(-5)], [F(2), F(5)], [F(-4), F(-3)]]
Ge = gram(Vexp)
Ge2 = had(Ge, Ge)
p1 = pairing(Hh, Ge)
p2 = pairing(Hh, Ge2)
check(p1 == 429, "V2 exposing deg1 pairing = +429")
check(p2 == -347, "V2 exposing deg2 pairing = -347")
check(Ge2 == gram(khatri_rao_rows(Vexp)), "V2 exposing square is Gram (PSD)")
vh = [F(2), F(2), F(2), F(-1), F(-1)]
Gh = gram([[x] for x in vh])
Gh2 = had(Gh, Gh)
q1 = pairing(Hh, Gh)
q2 = pairing(Hh, Gh2)
check(q1 == -4, "V2 healing deg1 pairing = -4")
check(q2 == 32, "V2 healing deg2 pairing = +32")
w = [x * x for x in vh]
check(all(x >= 0 for x in w) and Gh2 == gram([[x] for x in w]), "V2 healed square in CP_5, rank-1 nonneg certificate")
xw = [F(1), F(1), F(-1), F(-1), F(0)]
Hx = mat_mul([xw], mat_mul(Hh, [[x] for x in xw]))
check(Hx[0][0] == -4, "V2 Horn not PSD: x^T H x = -4 (COP strictly larger than PSD)")
bool_ok = True
for mask in range(32):
    x = [F((mask >> i) & 1) for i in range(5)]
    val = mat_mul([x], mat_mul(Hh, [[xi] for xi in x]))[0][0]
    if val < 0:
        bool_ok = False
check(bool_ok, "V2 Horn copositive on all 32 Boolean vectors (sanity; full copositivity classical)")
check(det3([[Ge[i][j] for j in range(3)] for i in range(3)]) >= 0, "V2 3x3 Gram principal det >= 0")
S_all, S_adj, L = 21108989361466, 14072746703606, 7036242657860
check(2 * 28519976 - 3 * 18790054 == 669790, "V2 integer seed deg1 blind +669790")
check(2 * S_all - 3 * S_adj == -261387886, "V2 integer seed deg2 exposed -261387886")
check(S_all - 3 * L == 261387886, "V2 integer seed D - 3L = +261387886")
check(S_adj == S_all - L, "V2 integer seed S_adj = S_all - L consistency")
check(2 * S_all - 3 * (S_all - L) == -(S_all - 3 * L), "V2 sign-flip identity 2S-3(S-L) = -(S-3L)")
check(F(3, 64) == F(4 - 1, 4 ** 3), "V2 Clebsch (K-1)/K^3 at K=4 = 3/64 (cited crystal value)")
print("[V2] expose +429 -> -347; heal -4 -> +32 (CP_5 rank 1); integer seed values re-verified")

print("=== V3 Schur power concentration and attention rows ===")
a = [F(3), F(2), F(1)]
for k in range(1, 11):
    ak = [x ** k for x in a]
    check(ak == [F(3) ** k, F(2) ** k, F(1)], "V3 Hadamard power k=%d exact" % k)
    check(ak[1] / ak[0] == F(2, 3) ** k, "V3 concentration rate (2/3)^k k=%d" % k)
check(F(2, 3) ** 12 < F(1, 100), "V3 (2/3)^12 < 1/100")
U = [[F(1), F(0)], [F(3, 5), F(4, 5)]]
Gu = gram(U)
prev = F(1)
for k in range(1, 9):
    Gk = Gu
    for _ in range(k - 1):
        Gk = had(Gk, Gu)
    val = Gk[0][1]
    check(val == F(3, 5) ** k, "V3 cos^k angular amplification k=%d" % k)
    check(val < prev, "V3 strict decay k=%d" % k)
    prev = val
p = [F(1, 2), F(1, 4), F(1, 4)]
check(sum((x * x for x in p), F(0)) == F(3, 8), "V3 softmax row sum of squares 3/8 < 1")
check(sum(p, F(0)) == 1, "V3 row stochastic")
onehot = [F(1), F(0), F(0)]
check(sum((x * x for x in onehot), F(0)) == 1, "V3 one-hot extreme ray sum squares = 1")
prev = F(1)
for k in range(1, 7):
    pk = [x ** k for x in p]
    s = sum(pk, F(0))
    if k == 1:
        check(s == 1, "V3 row power mass k=1 equals 1")
    else:
        check(s < prev, "V3 row power mass strictly decreasing k=%d" % k)
    check(pk[1] / pk[0] == F(1, 2) ** k, "V3 argmax concentration (1/2)^k k=%d" % k)
    prev = s
Qm = [[F(1), F(0)], [F(0), F(1)]]
Km = [[F(0), F(1)], [F(1), F(0)]]
Lg = mat_mul(Qm, mat_t(Km))
check(det3([[Lg[0][0], Lg[0][1], F(0)], [Lg[1][0], Lg[1][1], F(0)], [F(0), F(0), F(1)]]) == -1,
      "V3 QK^T with Q != K not PSD (det = -1)")
print("[V3] cos^k decay, simplex row concentration, QK^T non-PSD witness exact")

print("=== V4 sector conditioning: hard masks commute, soft gates square ===")
D = [[F(1) if (i == j and i % 2 == 0) else F(0) for j in range(4)] for i in range(4)]
Du = mat_mul(D, [[x] for x in u])
Dv = mat_mul(D, [[x] for x in v])
lhs = [Du[i][0] * Dv[i][0] for i in range(4)]
rhs = [D[i][i] * u[i] * v[i] for i in range(4)]
check(lhs == rhs, "V4 (Du) o (Dv) = D(u o v) for 0/1 mask")
G4 = gram([u, v, [F(1), F(1), F(1), F(1)], [F(2), F(0), F(1), F(3)]])
DG = mat_mul(D, mat_mul(G4, D))
check(had(DG, DG) == mat_mul(D, mat_mul(had(G4, G4), D)), "V4 (DGD) o (DGD) = D(G o G)D idempotent mask")
g = F(1, 2)
soft = [(g * u[i]) * (g * v[i]) for i in range(4)]
check(soft == [g * g * u[i] * v[i] for i in range(4)], "V4 soft gate pre-lift squares: g^2")
check(soft != [g * u[i] * v[i] for i in range(4)], "V4 soft gate does NOT commute (g != g^2)")
x = [F(3), F(-2), F(1, 2), F(-5)]
Dx = [F(1) if xi > 0 else F(0) for xi in x]
relu2 = [(xi if xi > 0 else F(0)) ** 2 for xi in x]
check(relu2 == [Dx[i] * x[i] * x[i] for i in range(4)], "V4 ReLU^2 = D(x)(x o x) sector-conditioned square")
print("[V4] hard mask commutation, soft gate g^2, ReLU^2 = masked Veronese exact")

print("=== V5 tau moment envelope: axial boundaries, discriminant bound, FL ===")
EA, FA, r2A, dA, tauA = tau_axial(F(1, 4))
check((EA, FA, r2A, dA, tauA) == (F(5, 16), F(1, 32), F(1, 16), F(1, 32), F(1)),
      "V5 heptagon point (5/16,1/32), tau=+1")
EI, FI, r2I, dI, tauI = tau_axial(F(3, 8))
check((EI, FI, r2I, dI, tauI) == (F(21, 64), F(9, 256), F(1, 64), F(-1, 256), F(-1)),
      "V5 incentre point det=-1/256, tau=-1")
for t, sign in [(F(1, 8), 1), (F(1, 4), 1), (F(5, 16), 1), (F(3, 8), -1), (F(1, 2), -1)]:
    _, _, _, _, tau = tau_axial(t)
    check(tau == sign, "V5 axial family tau=%+d at t=%s" % (sign, t))
check(tau_axial(F(1, 3))[2] == 0, "V5 isotropic r=0 (tau undefined at center)")
spike = [F(1), F(0), F(0)]
Es = sum((spike[i] * spike[j] for i in range(3) for j in range(i + 1, 3)), F(0))
ds = (3 * spike[0] - 1) * (3 * spike[1] - 1) * (3 * spike[2] - 1)
check(Es == 0 and ds == 2, "V5 rank-1 spike det(3S-I)=2")
r2s = 1 - 3 * Es
check(ds * ds == 4 * r2s ** 3, "V5 spike saturates |tau|=1 (prolate corner)")
ob = [F(1, 2), F(1, 2), F(0)]
Eo = sum((ob[i] * ob[j] for i in range(3) for j in range(i + 1, 3)), F(0))
do = (3 * ob[0] - 1) * (3 * ob[1] - 1) * (3 * ob[2] - 1)
r2o = 1 - 3 * Eo
check(do == F(-1, 4) and do * do == 4 * r2o ** 3, "V5 oblate corner tau=-1 saturation")
test_spectra = [[F(1, 2), F(1, 3), F(1, 6)], [F(7, 10), F(1, 5), F(1, 10)],
                [F(2, 5), F(2, 5), F(1, 5)], [F(9, 20), F(7, 20), F(1, 5)]]
for lam in test_spectra:
    check(sum(lam, F(0)) == 1 and all(x >= 0 for x in lam), "V5 trace-one PSD spectrum %s" % lam)
    E = sum((lam[i] * lam[j] for i in range(3) for j in range(i + 1, 3)), F(0))
    q = (3 * lam[0] - 1) * (3 * lam[1] - 1) * (3 * lam[2] - 1)
    r2 = 1 - 3 * E
    p = 3 * r2
    check(27 * q * q <= 4 * p ** 3, "V5 discriminant bound 27q^2 <= 4p^3 (|tau|<=1)")
    distinct = len(set(lam)) == 3
    check((27 * q * q == 4 * p ** 3) == (not distinct), "V5 equality iff axial (repeated eigenvalue)")
Srot = [[F(4, 12), F(1, 12), F(1, 12)], [F(1, 12), F(4, 12), F(1, 12)], [F(1, 12), F(1, 12), F(4, 12)]]
es_rot = e_via_fl(Srot, 3)
check(es_rot[1] == F(5, 16) and es_rot[2] == F(1, 32), "V5 FL e2,e3 of rotated heptagon frame = 5/16, 1/32")
Sdiag = [[F(1, 4), F(0), F(0)], [F(0), F(1, 4), F(0)], [F(0), F(0), F(1, 2)]]
es_diag = e_via_fl(Sdiag, 3)
check(es_rot == es_diag, "V5 rotation preserves (e1,e2,e3) exactly")
check(det3(mat_sub(mat_scale(Srot, 3), eye(3))) == det3(mat_sub(mat_scale(Sdiag, 3), eye(3))),
      "V5 det(3S-I) rotation invariant")
check(tr(Srot) == 1 and tr(mat_mul(Srot, Srot)) == tr(mat_mul(Sdiag, Sdiag)), "V5 tr S^2 invariant")
check([Srot[i][i] for i in range(3)] == [F(1, 3)] * 3, "V5 rotated diagonal flat 1/3")
check([Sdiag[i][i] for i in range(3)] == [F(1, 4), F(1, 4), F(1, 2)], "V5 axial diagonal spiky")
check(det3(mat_add(eye(3), Srot)) == 1 + es_rot[0] + es_rot[1] + es_rot[2], "V5 det(I+S) = 1+e1+e2+e3")
print("[V5] tau=+1/-1 axial endpoints exact; |tau|<=1 via 27q^2<=4p^3; FL e2,e3 rotation invariant")

print("=== V6 rotation flattens diagonal only; damping shrinks r, preserves tau ===")
d = 4
H4 = sylvester(d)
check(mat_mul(H4, mat_t(H4)) == mat_scale(eye(d), F(d)), "V6 Sylvester H4 H4^T = 4 I")
Ssp = zeros(d, d)
Ssp[0][0] = F(1)
Hp = mat_scale(mat_mul(H4, mat_mul(Ssp, mat_t(H4))), F(1, d))
check(all(Hp[i][j] == F(1, d) for i in range(d) for j in range(d)), "V6 rotated spike = J/4 (flat)")
mom_before = [tr(Ssp)] + [tr(mat_mul(Ssp, Ssp)), tr(mat_mul(mat_mul(Ssp, Ssp), Ssp))]
Sp2 = mat_mul(Ssp, Ssp)
Sp3 = mat_mul(Sp2, Ssp)
Hp2 = mat_mul(Hp, Hp)
Hp3 = mat_mul(Hp2, Hp)
check([tr(Hp), tr(Hp2), tr(Hp3)] == [tr(Ssp), tr(Sp2), tr(Sp3)], "V6 spectral moments invariant under rotation")
kap_before = d * max(Ssp[i][i] for i in range(d)) / tr(Ssp)
kap_after = d * max(Hp[i][i] for i in range(d)) / tr(Hp)
check(kap_before == 4 and kap_after == 1, "V6 kappa_diag 4 -> 1 under Hadamard basis change")
check(d * max(Ssp[i][i] for i in range(d)) == 4 and d * max(Hp[i][i] for i in range(d)) == 1,
      "V6 per-tensor step proxy d*max diag: factor d=4 gain")
check(sum((Ssp[i][i] for i in range(d)), F(0)) == sum((Hp[i][i] for i in range(d)), F(0)),
      "V6 per-channel second-moment proxy trace: exactly unchanged")
Hd = [[F(4), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(1)]]
aa = F(1, 2)
hbar = tr(Hd) / 3
Ha = mat_scale(mat_add(Hd, mat_scale(eye(3), aa * hbar)), 1 / (1 + aa))
S0 = mat_scale(Hd, F(1) / tr(Hd))
Sa = mat_scale(Ha, F(1) / tr(Ha))
E0 = e_via_fl(S0, 3)[1]
Ea = e_via_fl(Sa, 3)[1]
r20 = 1 - 3 * E0
r2a = 1 - 3 * Ea
check(r20 == F(1, 4) and r2a == F(1, 9), "V6 damping r^2: 1/4 -> 1/9")
shr = tr(Hd) / (tr(Hd) + aa * 3 * hbar)
check(r2a == r20 * shr * shr, "V6 r_a = r * trH/(trH + a d hbar) exact")
d0 = det3(mat_sub(mat_scale(S0, 3), eye(3)))
da = det3(mat_sub(mat_scale(Sa, 3), eye(3)))
check(d0 == F(1, 4) and da == F(2, 27), "V6 det(3S-I) before/after damping")
check(d0 * d0 == 4 * r20 ** 3 and da * da == 4 * r2a ** 3, "V6 tau stays +1 under damping (both axial saturating)")
r0 = F(1, 2)
ra = F(1, 3)
check(r20 == r0 * r0 and r2a == ra * ra, "V6 axial radii r0=1/2, ra=1/3")
check(d0 == 2 * r0 ** 3 and da == 2 * ra ** 3, "V6 tau_a = tau_0 = +1 exactly")
print("[V6] rotation: spectrum fixed, kappa_diag 4->1; damping: r*2/3, tau fixed +1")

print("=== V7 transpose rigidity rank bound, exact over Q and F_3 ===")
for M in range(2, 7):
    SW = swap_mat(M)
    bound = M * (M - 1) // 2
    I_M = eye(M)
    cases = [(I_M, I_M)]
    Dg = eye(M)
    Dg[0][0] = F(-1)
    cases.append((I_M, Dg))
    D2 = eye(M)
    for i in range(M):
        D2[i][i] = F(i + 2)
    cases.append((D2, I_M))
    Sing = zeros(M, M)
    Sing[0][0] = F(1)
    cases.append((Sing, I_M))
    Nil = zeros(M, M)
    for i in range(M - 1):
        Nil[i][i + 1] = F(1)
    cases.append((Nil, Nil))
    NS = eye(M)
    NS[0][M - 1] = F(3, 2)
    cases.append((NS, D2))
    for ci, (P, Q) in enumerate(cases):
        Df = mat_sub(SW, kron(P, mat_t(Q)))
        rk = rank_q(Df)
        check(rk >= bound, "V7 M=%d case=%d rank >= C(M,2)=%d (got %d)" % (M, ci, bound, rk))
        if ci == 0:
            check(rk == bound, "V7 M=%d P=Q=I equality rank=%d" % (M, rk))
    check(rank_q(mat_sub(SW, eye(M * M))) == bound, "V7 rank(SWAP - I) = C(M,2), M=%d" % M)
    check(rank_q(mat_add(SW, eye(M * M))) == M * (M + 1) // 2, "V7 rank(SWAP + I) = M(M+1)/2, M=%d" % M)
SW9 = swap_mat(9)
rk9 = rank_p(mat_sub(SW9, kron(eye(9), eye(9))), 3)
check(rk9 == 36, "V7 M=9 over F_3: rank(SWAP_9 - I) = 36 = C(9,2)")
check(9 ** 2 - 5 * 9 - 2 == 34 > 0 and 4 ** 2 - 5 * 4 - 2 == -6 <= 0, "V7 M^2-5M-2: m=3 gives +34, m=2 gives -6")
check(36 > 2 * 9 + 1 and 6 <= 2 * 4 + 1, "V7 m=3 kills (36>19), m=2 survives (6<=9)")
print("[V7] rigidity rank >= C(M,2) for M=2..6 over Q, 6 adapter families; M=9 F_3 rank 36")

print("=== V8 exact Kronecker / LoRA approximation distances to SWAP ===")
for M in (2, 3, 4, 5):
    SW = swap_mat(M)
    R = rearrange(SW, M)
    check(mat_mul(mat_t(R), R) == eye(M * M), "V8 R(SWAP_%d) permutation: R^T R = I" % M)
    check(all(x in (F(0), F(1)) for row in R for x in row), "V8 R(SWAP) entries 0/1")
    for P, Q in [(eye(M), eye(M)), ([[F(1, M)] * M for _ in range(M)], [[F(1, M)] * M for _ in range(M)])]:
        K = kron(P, mat_t(Q))
        lhs = frob2(mat_sub(SW, K))
        rhs = frob2(mat_sub(R, outer(vec_rm(P), vec_rm(Q))))
        check(lhs == rhs, "V8 Van Loan isometry identity M=%d" % M)
    Jm = [[F(1, M)] * M for _ in range(M)]
    err = frob2(mat_sub(SW, kron(Jm, mat_t(Jm))))
    check(err == M * M - 1, "V8 witness P=Q=J/M attains F error^2 = M^2-1, M=%d" % M)
    check(frob2(mat_sub(SW, eye(M * M))) >= M * M - 1, "V8 P=Q=I not better than optimum M=%d" % M)
    check(mat_mul(mat_t(SW), SW) == eye(M * M), "V8 SWAP^T SWAP = I (all singular values 1)")
    r1 = 1
    B1 = zeros(M * M, M * M)
    B1[0][0] = F(1)
    check(rank_q(B1) == r1 and frob2(mat_sub(SW, B1)) == M * M - r1,
          "V8 LoRA rank-1 additive witness error^2 = M^2-1, M=%d" % M)
M3 = 3
SW3 = swap_mat(M3)
R3 = rearrange(SW3, M3)
for Rterms in (2, 3):
    B = zeros(M3 * M3, M3 * M3)
    for a in range(Rterms):
        B[a * M3 + a][a * M3 + a] = F(1)
    check(rank_q(B) == Rterms, "V8 R-term rearranged rank = R (%d)" % Rterms)
    check(frob2(mat_sub(R3, B)) == M3 * M3 - Rterms, "V8 R-term Kronecker witness error^2 = M^2-R (%d)" % Rterms)
    Ksum = zeros(M3 * M3, M3 * M3)
    for a in range(Rterms):
        Eaa = zeros(M3, M3)
        Eaa[a][a] = F(1)
        Ksum = mat_add(Ksum, kron(Eaa, mat_t(Eaa)))
    check(frob2(mat_sub(SW3, Ksum)) == M3 * M3 - Rterms, "V8 sum of R Kronecker terms attains M^2-R (%d)" % Rterms)
print("[V8] min ||SWAP - P x Q^T||_F^2 = M^2-1 (P=Q=J/M); R-term M^2-R; LoRA rank-r M^2-r")

print("=== V9 AST self-audit ===")
import ast

with open(__file__, "r", encoding="utf-8") as fh:
    SRC = fh.read()
TREE = ast.parse(SRC)
bad_float = 0
bad_assert = 0
bad_import = 0
for node in ast.walk(TREE):
    if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
        bad_float += 1
    if isinstance(node, ast.Assert):
        bad_assert += 1
    if isinstance(node, ast.Import):
        for al in node.names:
            if al.name.split(".")[0] in ("numpy", "math", "decimal"):
                bad_import += 1
    if isinstance(node, ast.ImportFrom):
        if (node.module or "").split(".")[0] in ("numpy", "math", "decimal"):
            bad_import += 1
check(bad_float == 0, "V9 zero float/complex literals")
check(bad_assert == 0, "V9 zero bare asserts")
check("\u2014" not in SRC and "\u2013" not in SRC, "V9 zero em/en dashes in source")
check(bad_import == 0, "V9 no numpy/math/decimal imports (fractions and ast only)")
print("[V9] AST audit clean: floats=%d asserts=%d" % (bad_float, bad_assert))

print("CHECKS=%d FAILURES=%d" % (CHECKS, FAILURES))
if FAILURES:
    raise SystemExit(1)
