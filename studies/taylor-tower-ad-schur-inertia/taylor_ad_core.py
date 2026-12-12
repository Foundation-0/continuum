"""TaylorAD exact-Q truncated Taylor ring Q[eps]/(eps^3), GUW Hessian, Schur inertia."""

import sys

sys.dont_write_bytecode = True

from fractions import Fraction

SER_LEN = 3
POW_MAX = 8
MAT_MAX = 3


def require(cond, msg):
    if not cond:
        raise ValueError(msg)
    return True


def _is_q(v):
    return type(v) is Fraction


def _is_int(v):
    return type(v) is int


def to_q(v):
    require(_is_q(v) or _is_int(v), "non_exact_coeff")
    if _is_q(v):
        return v
    return Fraction(v, 1)


def q_div(p, q):
    require(_is_q(p) and _is_q(q), "q_div_type")
    require(q != Fraction(0, 1), "q_div_zero")
    return Fraction(p.numerator * q.denominator, p.denominator * q.numerator)


def make_ser(c0, c1, c2):
    return (to_q(c0), to_q(c1), to_q(c2))


def check_ser(s):
    require(type(s) is tuple, "ser_type")
    require(len(s) == SER_LEN, "ser_len")
    require(_is_q(s[0]) and _is_q(s[1]) and _is_q(s[2]), "ser_coeff_type")
    return s


def ser_const(q):
    return make_ser(q, 0, 0)


def ser_seed(x0):
    return make_ser(x0, 1, 0)


def ser_zero():
    return make_ser(0, 0, 0)


def ser_one():
    return make_ser(1, 0, 0)


def ser_add(a, b):
    check_ser(a)
    check_ser(b)
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def ser_neg(a):
    check_ser(a)
    return (-a[0], -a[1], -a[2])


def ser_sub(a, b):
    check_ser(a)
    check_ser(b)
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def ser_mul(a, b):
    check_ser(a)
    check_ser(b)
    c0 = a[0] * b[0]
    c1 = a[0] * b[1] + a[1] * b[0]
    c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0]
    return (c0, c1, c2)


def ser_recip(w):
    check_ser(w)
    require(w[0] != Fraction(0, 1), "recip_zero_c0")
    s0 = q_div(Fraction(1, 1), w[0])
    s1 = q_div(-(w[1] * s0), w[0])
    s2 = q_div(-(w[1] * s1 + w[2] * s0), w[0])
    return (s0, s1, s2)


def ser_div(u, w):
    check_ser(u)
    check_ser(w)
    require(w[0] != Fraction(0, 1), "div_zero_c0")
    return ser_mul(u, ser_recip(w))


def ser_pow(a, n):
    check_ser(a)
    require(_is_int(n), "pow_type")
    require(n >= 0, "pow_negative")
    require(n <= POW_MAX, "pow_over_bound")
    out = ser_one()
    k = 0
    while k < n:
        out = ser_mul(a, out)
        k = k + 1
    return out


def first_deriv(s):
    check_ser(s)
    return s[1]


def second_deriv(s):
    check_ser(s)
    return Fraction(2, 1) * s[2]


def eval_dag(node, env):
    require(type(node) is tuple, "dag_type")
    require(len(node) >= 2, "dag_len")
    require(type(env) is dict, "env_type")
    op = node[0]
    require(
        op in ("const", "var", "add", "sub", "neg", "mul", "div", "pow"),
        "dag_unknown_op",
    )
    if op == "const":
        require(len(node) == 2, "dag_const_len")
        return ser_const(node[1])
    if op == "var":
        require(len(node) == 2, "dag_var_len")
        require(node[1] in env, "dag_missing_var")
        return check_ser(env[node[1]])
    if op == "neg":
        require(len(node) == 2, "dag_neg_len")
        return ser_neg(eval_dag(node[1], env))
    if op == "pow":
        require(len(node) == 3, "dag_pow_len")
        return ser_pow(eval_dag(node[1], env), node[2])
    require(len(node) == 3, "dag_bin_len")
    left = eval_dag(node[1], env)
    right = eval_dag(node[2], env)
    if op == "add":
        return ser_add(left, right)
    if op == "sub":
        return ser_sub(left, right)
    if op == "mul":
        return ser_mul(left, right)
    return ser_div(left, right)


def dir_second_deriv_dag(node, x_name, y_name, x0, y0, u, v):
    require(x_name != y_name, "guw_same_var")
    env = {
        x_name: make_ser(x0, u, 0),
        y_name: make_ser(y0, v, 0),
    }
    return second_deriv(eval_dag(node, env))


def guw_hessian_dag(node, x_name, y_name, x0, y0):
    d11 = dir_second_deriv_dag(node, x_name, y_name, x0, y0, 1, 0)
    d22 = dir_second_deriv_dag(node, x_name, y_name, x0, y0, 0, 1)
    dsum = dir_second_deriv_dag(node, x_name, y_name, x0, y0, 1, 1)
    off = (dsum - d11 - d22) * Fraction(1, 2)
    return ((d11, off), (off, d22))


def quad_dir_c2(a, b, c, u, v):
    aq = to_q(a)
    bq = to_q(b)
    cq = to_q(c)
    uq = to_q(u)
    vq = to_q(v)
    return aq * uq * uq + Fraction(2, 1) * bq * uq * vq + cq * vq * vq


def quad_dir_d2(a, b, c, u, v):
    return Fraction(2, 1) * quad_dir_c2(a, b, c, u, v)


def guw_hessian_quad(a, b, c):
    d11 = quad_dir_d2(a, b, c, 1, 0)
    d22 = quad_dir_d2(a, b, c, 0, 1)
    dsum = quad_dir_d2(a, b, c, 1, 1)
    off = (dsum - d11 - d22) * Fraction(1, 2)
    return ((d11, off), (off, d22))


def check_mat2(m):
    require(type(m) is tuple, "mat_type")
    require(len(m) == 2, "mat_rows")
    require(type(m[0]) is tuple and type(m[1]) is tuple, "mat_row_type")
    require(len(m[0]) == 2 and len(m[1]) == 2, "mat_cols")
    require(
        _is_q(m[0][0]) and _is_q(m[0][1]) and _is_q(m[1][0]) and _is_q(m[1][1]),
        "mat_coeff_type",
    )
    return m


def mat2_symmetric(m):
    check_mat2(m)
    return m[0][1] == m[1][0]


def bareiss_pivot2(m):
    check_mat2(m)
    require(mat2_symmetric(m), "mat_not_symmetric")
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def schur_complement2(m):
    check_mat2(m)
    require(mat2_symmetric(m), "mat_not_symmetric")
    require(m[0][0] != Fraction(0, 1), "schur_singular_pivot")
    return m[1][1] - q_div(m[0][1] * m[1][0], m[0][0])


def schur_psd2(m):
    # Full symmetric 2x2 PSD relation, including singular-pivot boundary:
    # symmetric, a >= 0, c >= 0 and det = a*c - b*b >= 0.
    check_mat2(m)
    if not mat2_symmetric(m):
        return False
    if m[0][0] < Fraction(0, 1):
        return False
    if m[1][1] < Fraction(0, 1):
        return False
    return bareiss_pivot2(m) >= Fraction(0, 1)


def schur_pd2(m):
    # Symmetric 2x2 positive-definite: PSD with det > 0 (det > 0 and a >= 0
    # together force a > 0, since a == 0 gives det == -b*b <= 0).
    check_mat2(m)
    return schur_psd2(m) and bareiss_pivot2(m) > Fraction(0, 1)


def schur_inertia2(m):
    # Exact inertia (n_pos, n_neg, n_zero) of a symmetric 2x2 over Q.
    check_mat2(m)
    det = bareiss_pivot2(m)
    trace = m[0][0] + m[1][1]
    if det > Fraction(0, 1):
        if trace > Fraction(0, 1):
            return (2, 0, 0)
        return (0, 2, 0)
    if det < Fraction(0, 1):
        return (1, 1, 0)
    if trace > Fraction(0, 1):
        return (1, 0, 1)
    if trace < Fraction(0, 1):
        return (0, 1, 1)
    return (0, 0, 2)


def bareiss_det_int(mat):
    require(type(mat) is tuple, "bmat_type")
    n = len(mat)
    require(n >= 1, "bmat_empty")
    require(n <= MAT_MAX, "bmat_over_bound")
    rows = []
    for row in mat:
        require(type(row) is tuple, "bmat_row_type")
        require(len(row) == n, "bmat_not_square")
        new_row = []
        for v in row:
            require(_is_int(v), "bmat_coeff_type")
            new_row.append(v)
        rows.append(new_row)
    if n == 1:
        return rows[0][0]
    prev = 1
    sign = 1
    k = 0
    while k < n - 1:
        if rows[k][k] == 0:
            swap = -1
            r = k + 1
            while r < n:
                if rows[r][k] != 0:
                    swap = r
                    r = n
                else:
                    r = r + 1
            if swap == -1:
                return 0
            tmp = rows[k]
            rows[k] = rows[swap]
            rows[swap] = tmp
            sign = -sign
        i = k + 1
        while i < n:
            j = k + 1
            while j < n:
                num = rows[i][j] * rows[k][k] - rows[i][k] * rows[k][j]
                rows[i][j] = num // prev
                j = j + 1
            rows[i][k] = 0
            i = i + 1
        prev = rows[k][k]
        k = k + 1
    return sign * rows[n - 1][n - 1]


def check_etower(t):
    require(type(t) is tuple, "etower_type")
    require(len(t) == 2, "etower_len")
    require(_is_int(t[0]), "epoch_type")
    require(t[0] >= 0, "epoch_negative")
    check_ser(t[1])
    return t


def epoch_combine_mul(live, x, y):
    # Combining requires one common epoch that is currently live; a popped
    # epoch can no longer combine, and (see epoch_fresh) is never reissued.
    check_etower(x)
    check_etower(y)
    require(x[0] == y[0], "epoch_mismatch")
    require(epoch_is_live(live, x[0]), "epoch_not_live")
    return (x[0], ser_mul(x[1], y[1]))


def epoch_lift_const(outer, t):
    require(_is_int(outer), "epoch_type")
    require(outer >= 0, "epoch_negative")
    check_etower(t)
    return (outer, (t[1][0], Fraction(0, 1), Fraction(0, 1)))


def epoch_is_live(live, e):
    require(type(live) is tuple, "live_type")
    require(_is_int(e), "epoch_type")
    for v in live:
        require(_is_int(v), "live_epoch_type")
        if v == e:
            return True
    return False


def epoch_require_live(live, e):
    require(epoch_is_live(live, e), "epoch_not_live")
    return True


def epoch_fresh(issued_epochs, next_epoch):
    # Strict monotonic never-issued guard: issued_epochs is the full history
    # of epochs ever issued (popped epochs stay in it) and next_epoch is the
    # monotonic counter above every issued epoch. The fresh epoch is
    # next_epoch itself, which by construction was never issued before.
    require(type(issued_epochs) is tuple, "issued_type")
    require(_is_int(next_epoch), "next_epoch_type")
    require(next_epoch >= 0, "next_epoch_negative")
    for v in issued_epochs:
        require(_is_int(v), "issued_epoch_type")
        require(v >= 0, "issued_epoch_negative")
        require(v < next_epoch, "issued_not_below_next")
    return next_epoch


def epoch_issue(issued_epochs, next_epoch):
    # Issue the fresh epoch and advance the monotonic state exactly once:
    # returns (fresh, issued_epochs + (fresh,), next_epoch + 1).
    fresh = epoch_fresh(issued_epochs, next_epoch)
    return (fresh, issued_epochs + (fresh,), next_epoch + 1)


def verify_mul_cert(a, b, claimed):
    check_ser(claimed)
    return ser_mul(a, b) == claimed


def verify_hessian_cert(node, x_name, y_name, x0, y0, claimed):
    check_mat2(claimed)
    return guw_hessian_dag(node, x_name, y_name, x0, y0) == claimed


def verify_schur_psd_cert(m, claimed_psd):
    require(type(claimed_psd) is bool, "claimed_psd_type")
    return schur_psd2(m) == claimed_psd
