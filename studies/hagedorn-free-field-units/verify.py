# /// script
# dependencies = ["sympy==1.14.0"]
# ///
"""Factor the thermal Hagedorn polynomials over Z and isolate their positive roots."""

import argparse
from collections import Counter
from itertools import product
import json
import sys


def verify():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependency-path", help="optional path to installed SymPy")
    options = parser.parse_args()
    if options.dependency_path:
        sys.path.append(options.dependency_path)
    from sympy import Poly, ZZ, resultant, symbols

    y, u = symbols("y u")
    denominator = Poly((1 - y**2)**3, y, domain=ZZ)
    scalar = Poly(y**2 + y**4, y, domain=ZZ)
    vector = Poly(6*y**4 - 2*y**6, y, domain=ZZ)
    fermion = Poly(4*y**3, y, domain=ZZ)
    checks = 0

    def check(condition, description):
        nonlocal checks
        if not condition:
            raise ValueError(description)
        checks += 1

    def reverse(poly, degree):
        return Poly.from_list([poly.nth(i) for i in range(degree + 1)], y, domain=ZZ)

    def coeffs(poly):
        return [int(coef) for coef in poly.all_coeffs()]

    check(reverse(denominator, 6) == -denominator, "denominator reflection")
    check(reverse(scalar, 6) == scalar, "scalar reflection")
    check(reverse(fermion, 6) == fermion, "fermion reflection")
    check(vector - reverse(vector, 6) == 2*denominator, "vector reflection")

    samples = []
    failures = []
    degrees = Counter()
    for ns, nv, nf in product(range(7), repeat=3):
        if not (ns or nv or nf):
            continue
        content = [ns, nv, nf]
        numerator = ns*scalar + nv*vector + nf*fermion
        polynomial = denominator - numerator
        reflection = 2*nv
        check(numerator - reverse(numerator, 6) == reflection*denominator, content)
        check(reverse(polynomial, 6) - polynomial == (reflection - 2)*denominator, content)
        check(polynomial.eval(0) == 1 and polynomial.eval(1) < 0, content)
        cancelled = polynomial.gcd(denominator)
        cancellation = cancelled.degree()
        check(cancelled == Poly((1 + y)**cancellation, y, domain=ZZ), content)
        reduced = polynomial.exquo(cancelled)
        check(reduced.gcd(denominator.exquo(cancelled)).degree() == 0, content)
        scale, factors = polynomial.factor_list()
        rebuilt = Poly(scale, y, domain=ZZ)
        root_factors = []
        for factor, exponent in factors:
            rebuilt *= factor**exponent
            count = factor.count_roots(0, 1)
            if count:
                root_factors.append((factor, exponent, count))
        check(rebuilt == polynomial, content)
        check(len(root_factors) == 1 and root_factors[0][1:] == (1, 1), content)
        factor = root_factors[0][0]
        norm = (-1)**factor.degree() * factor.TC() / factor.LC()
        unit = factor.LC() == 1 and abs(norm) == 1
        raw_palindrome = polynomial == reverse(polynomial, 6)
        reduced_palindrome = reduced == reverse(reduced, reduced.degree())
        if raw_palindrome != (reflection == 2) or reduced_palindrome != (reflection == 2):
            failures.append({"content": content, "gate": "palindromicity"})
        if reflection == 2:
            trace_cubic = u**3 - (ns+6)*u - 4*nf
            check(resultant(trace_cubic, y*u-y*y-1, u) == -polynomial.as_expr(), content)
            check(Poly(trace_cubic, u, domain=ZZ).count_roots(2, None) == 1, content)
            if abs(norm) != 1 or not unit:
                failures.append({"content": content, "gate": "unit", "norm": str(norm)})
            degrees[factor.degree()] += 1
        row = {
            "content": content, "reflection": reflection, "polynomial": coeffs(polynomial),
            "cancelled_y_plus_1_power": cancellation, "reduced": coeffs(reduced),
            "factor_scale": int(scale), "factors": [[coeffs(f), e] for f, e in factors],
            "root_factor": coeffs(factor), "norm": str(norm), "unit": bool(unit),
            "palindromic": raw_palindrome, "reduced_palindromic": reduced_palindrome,
        }
        samples.append(row)
    anchor = next(row for row in samples if row["content"] == [6, 1, 4])
    check(anchor["root_factor"] == [1, -4, 1] and anchor["cancelled_y_plus_1_power"] == 3,
          "N=4 calibration")
    check(len(samples) == 342, "census scope")
    check(sum(degrees.values()) == 49, "one-vector scope")
    return {
        "verdict": "KILL_GATE_TRIPPED" if failures else "SURVIVES",
        "checks": checks, "contents": len(samples), "one_vector": sum(degrees.values()),
        "one_vector_root_degrees": dict(degrees), "counterexamples": failures, "rows": samples,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True))
