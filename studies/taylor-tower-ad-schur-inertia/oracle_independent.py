"""Independent oracle: monomial-expansion formal differentiation (no core import)."""

import sys

sys.dont_write_bytecode = True

from fractions import Fraction


def _fail(msg):
    raise ValueError(msg)


def _q(v):
    if type(v) is Fraction:
        return v
    if type(v) is int:
        return Fraction(v, 1)
    _fail("oracle_non_exact")


def _div(p, q):
    if q == Fraction(0, 1):
        _fail("oracle_div_zero")
    return Fraction(p.numerator * q.denominator, p.denominator * q.numerator)


def oracle_series_product(xs, ys):
    if type(xs) is not tuple or type(ys) is not tuple:
        _fail("oracle_ser_type")
    if len(xs) != 3 or len(ys) != 3:
        _fail("oracle_ser_len")
    out = [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
    i = 0
    while i < 3:
        j = 0
        while j < 3:
            out[i + j] = out[i + j] + _q(xs[i]) * _q(ys[j])
            j = j + 1
        i = i + 1
    return (out[0], out[1], out[2])


def oracle_series_add(xs, ys, sign):
    if type(xs) is not tuple or type(ys) is not tuple:
        _fail("oracle_ser_type")
    if len(xs) != 3 or len(ys) != 3:
        _fail("oracle_ser_len")
    if sign > 0:
        return (_q(xs[0]) + _q(ys[0]), _q(xs[1]) + _q(ys[1]), _q(xs[2]) + _q(ys[2]))
    return (_q(xs[0]) - _q(ys[0]), _q(xs[1]) - _q(ys[1]), _q(xs[2]) - _q(ys[2]))


def oracle_series_quotient(us, ws):
    if type(us) is not tuple or type(ws) is not tuple:
        _fail("oracle_ser_type")
    if len(us) != 3 or len(ws) != 3:
        _fail("oracle_ser_len")
    w0 = _q(ws[0])
    if w0 == Fraction(0, 1):
        _fail("oracle_div_zero_c0")
    # Independent route (not the core's triangular recurrence): factor
    # w = w0 * (1 + t) with t nilpotent and invert by the truncated Neumann
    # sum 1 - t + t*t, scale by 1/w0, multiply, then verify s * w == u.
    t = (Fraction(0, 1), _div(_q(ws[1]), w0), _div(_q(ws[2]), w0))
    t2 = oracle_series_product(t, t)
    one = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
    inv_unit = oracle_series_add(oracle_series_add(one, t, -1), t2, 1)
    inv_w0 = _div(Fraction(1, 1), w0)
    recip = (inv_unit[0] * inv_w0, inv_unit[1] * inv_w0, inv_unit[2] * inv_w0)
    s = oracle_series_product((_q(us[0]), _q(us[1]), _q(us[2])), recip)
    check = oracle_series_product(s, (_q(ws[0]), _q(ws[1]), _q(ws[2])))
    if check != (_q(us[0]), _q(us[1]), _q(us[2])):
        _fail("oracle_quotient_mismatch")
    return s


def _poly_clean(p):
    out = {}
    for key in p:
        if p[key] != Fraction(0, 1):
            out[key] = p[key]
    return out


def _poly_add(p, q, sign):
    out = dict(p)
    for key in q:
        base = out.get(key, Fraction(0, 1))
        if sign > 0:
            out[key] = base + q[key]
        else:
            out[key] = base - q[key]
    return _poly_clean(out)


def _poly_mul(p, q):
    out = {}
    for ka in p:
        for kb in q:
            key = (ka[0] + kb[0], ka[1] + kb[1])
            out[key] = out.get(key, Fraction(0, 1)) + p[ka] * q[kb]
    return _poly_clean(out)


def _poly_pow(p, n):
    if type(n) is not int:
        _fail("oracle_pow_type")
    if n < 0:
        _fail("oracle_pow_negative")
    if n > 8:
        _fail("oracle_pow_over_bound")
    out = {(0, 0): Fraction(1, 1)}
    k = 0
    while k < n:
        out = _poly_mul(out, p)
        k = k + 1
    return out


def oracle_expand(node, x_name, y_name):
    if type(node) is not tuple or len(node) < 2:
        _fail("oracle_dag_shape")
    op = node[0]
    if op == "const":
        return _poly_clean({(0, 0): _q(node[1])})
    if op == "var":
        if node[1] == x_name:
            return {(1, 0): Fraction(1, 1)}
        if node[1] == y_name:
            return {(0, 1): Fraction(1, 1)}
        _fail("oracle_unknown_var")
    if op == "neg":
        p = oracle_expand(node[1], x_name, y_name)
        return _poly_add({}, p, -1)
    if op == "pow":
        return _poly_pow(oracle_expand(node[1], x_name, y_name), node[2])
    if op in ("add", "sub", "mul"):
        left = oracle_expand(node[1], x_name, y_name)
        right = oracle_expand(node[2], x_name, y_name)
        if op == "add":
            return _poly_add(left, right, 1)
        if op == "sub":
            return _poly_add(left, right, -1)
        return _poly_mul(left, right)
    if op == "div":
        dens = oracle_expand(node[2], x_name, y_name)
        if set(dens.keys()) != {(0, 0)}:
            _fail("oracle_div_nonconst")
        den = dens[(0, 0)]
        if den == Fraction(0, 1):
            _fail("oracle_div_zero")
        num = oracle_expand(node[1], x_name, y_name)
        out = {}
        for key in num:
            out[key] = _div(num[key], den)
        return _poly_clean(out)
    _fail("oracle_unknown_op")


def _poly_partial(p, which):
    out = {}
    for key in p:
        ex = key[which]
        if ex > 0:
            if which == 0:
                nk = (key[0] - 1, key[1])
            else:
                nk = (key[0], key[1] - 1)
            out[nk] = out.get(nk, Fraction(0, 1)) + p[key] * Fraction(ex, 1)
    return _poly_clean(out)


def _poly_value(p, x0, y0):
    total = Fraction(0, 1)
    for key in p:
        term = p[key]
        i = 0
        while i < key[0]:
            term = term * x0
            i = i + 1
        j = 0
        while j < key[1]:
            term = term * y0
            j = j + 1
        total = total + term
    return total


def oracle_eval_series(node, x_name, y_name, x_ser, y_ser):
    # Series evaluation of any DAG (including non-constant denominators)
    # built only from the oracle's own product/quotient/add primitives.
    if type(node) is not tuple or len(node) < 2:
        _fail("oracle_dag_shape")
    op = node[0]
    if op == "const":
        return (_q(node[1]), Fraction(0, 1), Fraction(0, 1))
    if op == "var":
        if node[1] == x_name:
            return (_q(x_ser[0]), _q(x_ser[1]), _q(x_ser[2]))
        if node[1] == y_name:
            return (_q(y_ser[0]), _q(y_ser[1]), _q(y_ser[2]))
        _fail("oracle_unknown_var")
    if op == "neg":
        s = oracle_eval_series(node[1], x_name, y_name, x_ser, y_ser)
        return (-s[0], -s[1], -s[2])
    if op == "pow":
        if type(node[2]) is not int:
            _fail("oracle_pow_type")
        if node[2] < 0:
            _fail("oracle_pow_negative")
        if node[2] > 8:
            _fail("oracle_pow_over_bound")
        base = oracle_eval_series(node[1], x_name, y_name, x_ser, y_ser)
        out = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
        k = 0
        while k < node[2]:
            out = oracle_series_product(base, out)
            k = k + 1
        return out
    if op in ("add", "sub", "mul", "div"):
        left = oracle_eval_series(node[1], x_name, y_name, x_ser, y_ser)
        right = oracle_eval_series(node[2], x_name, y_name, x_ser, y_ser)
        if op == "add":
            return oracle_series_add(left, right, 1)
        if op == "sub":
            return oracle_series_add(left, right, -1)
        if op == "mul":
            return oracle_series_product(left, right)
        return oracle_series_quotient(left, right)
    _fail("oracle_unknown_op")


def _oracle_grad_hess_series(node, x_name, y_name, xq, yq):
    def seeded(u, v):
        return oracle_eval_series(
            node,
            x_name,
            y_name,
            (xq, _q(u), Fraction(0, 1)),
            (yq, _q(v), Fraction(0, 1)),
        )

    gx = seeded(1, 0)[1]
    gy = seeded(0, 1)[1]
    d11 = Fraction(2, 1) * seeded(1, 0)[2]
    d22 = Fraction(2, 1) * seeded(0, 1)[2]
    dsum = Fraction(2, 1) * seeded(1, 1)[2]
    off = (dsum - d11 - d22) * Fraction(1, 2)
    return ((gx, gy), ((d11, off), (off, d22)))


def oracle_gradient_hessian(node, x_name, y_name, x0, y0):
    xq = _q(x0)
    yq = _q(y0)
    try:
        p = oracle_expand(node, x_name, y_name)
    except ValueError as exc:
        if str(exc) == "oracle_div_nonconst":
            return _oracle_grad_hess_series(node, x_name, y_name, xq, yq)
        raise
    px = _poly_partial(p, 0)
    py = _poly_partial(p, 1)
    pxx = _poly_partial(px, 0)
    pxy = _poly_partial(px, 1)
    pyy = _poly_partial(py, 1)
    grad = (_poly_value(px, xq, yq), _poly_value(py, xq, yq))
    hess = (
        (_poly_value(pxx, xq, yq), _poly_value(pxy, xq, yq)),
        (_poly_value(pxy, xq, yq), _poly_value(pyy, xq, yq)),
    )
    return (grad, hess)


def oracle_det2(m):
    return _q(m[0][0]) * _q(m[1][1]) - _q(m[0][1]) * _q(m[1][0])


def oracle_psd2(m):
    if _q(m[0][1]) != _q(m[1][0]):
        return False
    if _q(m[0][0]) < Fraction(0, 1):
        return False
    if _q(m[1][1]) < Fraction(0, 1):
        return False
    return oracle_det2(m) >= Fraction(0, 1)


def oracle_inertia2(m):
    # Independent inertia via PSD tests on m and -m plus determinant sign.
    if _q(m[0][1]) != _q(m[1][0]):
        _fail("oracle_mat_not_symmetric")
    det = oracle_det2(m)
    neg = ((-_q(m[0][0]), -_q(m[0][1])), (-_q(m[1][0]), -_q(m[1][1])))
    if det < Fraction(0, 1):
        return (1, 1, 0)
    if det > Fraction(0, 1):
        if oracle_psd2(m):
            return (2, 0, 0)
        return (0, 2, 0)
    if oracle_psd2(m) and oracle_psd2(neg):
        return (0, 0, 2)
    if oracle_psd2(m):
        return (1, 0, 1)
    return (0, 1, 1)


def oracle_epoch_fresh(issued_epochs, next_epoch):
    # Independent never-issued check via the maximum issued epoch.
    if type(issued_epochs) is not tuple:
        _fail("oracle_issued_type")
    if type(next_epoch) is not int:
        _fail("oracle_next_epoch_type")
    if next_epoch < 0:
        _fail("oracle_next_epoch_negative")
    top = -1
    for v in issued_epochs:
        if type(v) is not int:
            _fail("oracle_issued_epoch_type")
        if v < 0:
            _fail("oracle_issued_epoch_negative")
        if v > top:
            top = v
    if top >= next_epoch:
        _fail("oracle_issued_not_below_next")
    return next_epoch


def oracle_univariate_derivs(coeffs_asc, x0):
    # coeffs_asc: ascending coefficients (coeffs_asc[k] multiplies x^k).
    xq = _q(x0)
    val = Fraction(0, 1)
    power = Fraction(1, 1)
    for c in coeffs_asc:
        val = val + _q(c) * power
        power = power * xq
    d1 = Fraction(0, 1)
    power = Fraction(1, 1)
    idx = 0
    for c in coeffs_asc:
        if idx > 0:
            d1 = d1 + _q(c) * Fraction(idx, 1) * power
            power = power * xq
        idx = idx + 1
    d2 = Fraction(0, 1)
    power = Fraction(1, 1)
    idx = 0
    for c in coeffs_asc:
        if idx > 1:
            d2 = d2 + _q(c) * Fraction(idx * (idx - 1), 1) * power
            power = power * xq
        elif idx == 1:
            power = Fraction(1, 1)
        idx = idx + 1
    return (val, d1, d2)
