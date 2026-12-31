# Golden Ratio Keystone

What does it mean to count in base $\varphi$? A place to the left is worth $\varphi$, and two places to the right is worth $\varphi^{-2}$. Their sum is exactly 2, so $2$ is written `10.01`. This package lets you check that carry, see where the same equation turns up in geometry, and test where the connection stops.

Every number of the form $a+b\varphi$ with integer $a,b$ fits in two integer columns. Division by $\varphi$ sends $(a,b)$ to $(b-a,a)$, so every step is exact and reversible. Silver and bronze share the reversible arithmetic. The specific carry $2=t+t^{-2}$ selects the golden ratio.

## Lean proofs

The module imports only `Init` in Lean 4.36.0. It models the ring $\mathbb Z[X]/(X^2-mX-1)$ by integer pairs, with $m=1$ for the golden ratio. Lean checks the ring laws, the inverse and norm, the Fibonacci and Cassini identities, and the resulting rational ladder formulas. [Lean source](PhiKeystone.lean).

The geometry proofs check the squared radius, the axial and mixed fourth moments after clearing denominators, the sixth-moment defect, the covering trace obstruction for $V_{120}$, and the five entries of the scaled decagonal Schur row. The covering parameter and Schur couplings enter as supplied inputs.

## Exact computations

The Python verifier uses integers and rational arithmetic from the standard library. Its JSON records radix words, periods, the effect of changing the integer basis, finite rotation gaps and discrepancy, network and queue checks, and moments of finite point sets. [Verifier](verify_phi_keystone.py), [certificate](PHI_KEYSTONE_CERTIFICATE.json).

The fault tests change the verifier in memory and require each of 15 changes to fail at its intended check. [Fault tests](test_phi_keystone_faults.py).

## Scope

**N0** covers classical and inherited mathematics, including the quadratic return law, Cassini's identity and the standard design examples.

**N1** covers the local link between the carry, queue threshold, two-step recurrence and specified 12-point family, the period correction when the integer order changes, and the counterexamples that test those links. Both labels describe the scope of this package. [Arguments and falsifiers F1–F8](EXPLORATION.md).

The math in the exploration establishes the metallic-base termination and return laws, and explains the sphere integrals. Lean checks their listed algebraic components. The verifier checks the finite ranges in the certificate. Changing the shape family, weights or observation can change the result. At 12 samples, for example, silver beats gold on both reported spacing measures.

## Reproduction

Run these commands from this package directory. The toolchain file selects Lean 4.36.0.

```sh
lake --wfail build
lake env lean -DwarningAsError=true PhiKeystone.lean
lake env lean -DwarningAsError=true VerifyAxioms.lean
timeout 180s lake env "$HOME/.local/bin/leanchecker" --fresh PhiKeystone
```

The axiom audit prints dependencies for all 54 theorems and the ring instance. Of these, 21 have no axiom dependencies. Across the 55 results the only dependencies are `propext`, `Classical.choice` and `Quot.sound`. [Axiom audit](VerifyAxioms.lean).

```sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for script in verify_phi_keystone.py test_phi_keystone_faults.py; do
  python3 -I -B "$script"          > "$out/$script.base" 2> "$out/$script.base.err"
  python3 -I -O -B "$script"       > "$out/$script.opt"  2> "$out/$script.opt.err"
  python3 -I -B -W error "$script" > "$out/$script.warn" 2> "$out/$script.warn.err"
  python3 -I -O -B -W error "$script" > "$out/$script.both" 2> "$out/$script.both.err"
  for mode in base opt warn both; do
    test ! -s "$out/$script.$mode.err"
    cmp "$out/$script.base" "$out/$script.$mode"
  done
  sha256sum "$out/$script.base"
done
cmp "$out/verify_phi_keystone.py.base" PHI_KEYSTONE_CERTIFICATE.json
test "$(tail -n 1 "$out/test_phi_keystone_faults.py.base")" = 'PASS 15'
```

## Lean declaration inventory

The tables list all 67 named source declarations. That includes 54 theorems, one named instance, ten definitions, one structure and one abbreviation. Names are relative to `PhiKeystone`. For `ZMu` signatures, the surrounding namespace makes `m : Int` implicit where used.

### `ZMu` proofs

| Declaration | Type |
|---|---|
| `ext` | `{x y : ZMu m} (ha : x.a = y.a) (hb : x.b = y.b) : x = y` |
| `mul_coords` | `(x y : ZMu m) : x * y = ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + m * x.b * y.b⟩` |
| `add_coords` | `(x y : ZMu m) : x + y = ⟨x.a + y.a, x.b + y.b⟩` |
| `neg_coords` | `(x : ZMu m) : -x = ⟨-x.a, -x.b⟩` |
| `mul_comm` | `(x y : ZMu m) : x * y = y * x` |
| `commRing` | `Lean.Grind.CommRing (ZMu m)` |
| `norm_mul` | `(x y : ZMu m) : norm (x * y) = norm x * norm y` |

### `ZPhi` proofs

| Declaration | Type |
|---|---|
| `mul_coords` | `(x y : ZPhi) : x * y = ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩` |
| `N_mul` | `(x y : ZPhi) : N (x * y) = N x * N y` |
| `phi_norm` | `N φ = -1` |
| `phi_unit` | `φ * (φ - 1) = 1` |
| `phi_carry` | `2 = φ + (φ - 1)^2` |
| `phi_carry_cleared` | `φ^2 * 2 = φ^3 + 1` |
| `div_phi` | `(x : ZPhi) : x * (φ - 1) = ⟨x.b - x.a, x.a⟩` |
| `mul_div_phi` | `(x : ZPhi) : x * φ * (φ - 1) = x` |
| `div_mul_phi` | `(x : ZPhi) : x * (φ - 1) * φ = x` |
| `norm_phi_pow` | `(n : Nat) : N (φ^n) = (-1 : Int)^n` |
| `ico_radius_sq` | `(1 : ZPhi)^2 + φ^2 = 2 + φ` |

### `PhiKeystone` proofs

| Declaration | Type |
|---|---|
| `metallic_unit` | `(m : Int) : μ m * (μ m - (m : ZMu m)) = 1` |
| `metallic_carry_iff` | `(m : Int) : 2 = μ m + (μ m - (m : ZMu m)) ^ 2 ↔ m = 1` |
| `metallic_carry_cleared_iff` | `(m : Int) : (μ m)^2 * 2 = (μ m)^3 + 1 ↔ m = 1` |
| `F_add` | `(n : Nat) : F (n+2) = F n + F (n+1)` |
| `F_bounds` | `(n : Nat) : 0 ≤ F n ∧ 0 < F (n+1)` |
| `F_ne_zero` | `(n : Nat) (hn : 0 < n) : F n ≠ 0` |
| `phi_pow_succ` | `(n : Nat) : φ^(n+1) = ⟨F n, F (n+1)⟩` |
| `phi_pow` | `(n : Nat) (hn : 0 < n) : φ^n = ⟨F (n-1), F n⟩` |
| `cassini_succ` | `(n : Nat) : F (n+2) * F n - F (n+1) ^ 2 = (-1 : Int)^(n+1)` |
| `cassini` | `(n : Nat) (hn : 0 < n) : F (n+1) * F (n-1) - F n ^ 2 = (-1 : Int)^n` |
| `r_zero` | `r 0 = 1` |
| `r_step` | `(k : Nat) : r (k+1) = 1 + 1 / r k` |
| `ladder_difference` | `(n : Nat) (hn : 0 < n) : (F (n+2) : Rat) / (F (n+1) : Rat) - (F (n+1) : Rat) / (F n : Rat) = (-1 : Rat)^(n+1) / ((F n : Rat) * (F (n+1) : Rat))` |
| `wrong_sign_at_one` | `(F 3 : Rat) / (F 2 : Rat) - (F 2 : Rat) / (F 1 : Rat) ≠ (-1 : Rat)^1 / ((F 1 : Rat) * (F 2 : Rat))` |
| `ladder_cell_step` | `(k : Nat) : r (k+2) = 1 + r k / (1 + r k)` |
| `conjugate_product` | `(x : ZPhi) : x * ⟨x.a + x.b, -x.b⟩ = ⟨ZPhi.N x, 0⟩` |
| `ladder_error` | `(k : Nat) : φ^(k+1) * ⟨F (k+2), -F (k+1)⟩ = ⟨(-1 : Int)^(k+1), 0⟩` |
| `error_equality_at_one` | `(2 - φ) * φ^2 = 1` |
| `square_mod_five` | `(t : Int) : (t*t) % 5 = 0 ∨ (t*t) % 5 = 1 ∨ (t*t) % 5 = 4` |
| `norm_mod_five` | `(a b : Int) : (a^2 + a*b - b^2) % 5 = ((a - 2*b) * (a - 2*b)) % 5` |
| `no_norm_two_or_three` | `(a b : Int) : a^2 + a*b - b^2 ≠ 2 ∧ a^2 + a*b - b^2 ≠ -2 ∧ a^2 + a*b - b^2 ≠ 3 ∧ a^2 + a*b - b^2 ≠ -3` |
| `phi_relation` | `φ^2 = 1 + φ` |
| `phi_gap` | `(φ - 1)^2 = 2 - φ` |
| `ico_signed` | `(x y : ZPhi) (hx : x = 1 ∨ x = -1) (hy : y = φ ∨ y = -φ) : x^2 + y^2 + 0^2 = 2 + φ ∧ y^2 + 0^2 + x^2 = 2 + φ ∧ 0^2 + x^2 + y^2 = 2 + φ` |
| `v120_doubled` | `(3 * φ - 2)^2 + (3 * φ - 2) = 11 ∧ (3 * φ - 2) = ⟨-2, 3⟩` |
| `v120_no_half` | `(x : ZPhi) : 2 * x ≠ 3 * φ - 2` |
| `v120_no_integral_root` | `(x : ZPhi) : 4 * x^2 + 2 * x ≠ 11` |
| `ramified_five` | `s5^2 = 5` |
| `schur10_row` | `schur10 0 = 675 ∧ schur10 1 = ⟨-80, -40⟩ ∧ schur10 2 = ⟨-120, 40⟩ ∧ schur10 3 = schur10 2 ∧ schur10 4 = schur10 1` |
| `metallic_residual` | `(m : Int) : (μ m)^4 - 3 * (μ m)^2 + 1 = ((m : ZMu m)^2 - 1) * (μ m)^2` |
| `metallic_fourth_residual` | `(m : Int) : 5 * (1 + (μ m)^4) - 3 * (1 + (μ m)^2)^2 = 2 * ((μ m)^4 - 3 * (μ m)^2 + 1)` |
| `metallic_mixed_residual` | `(m : Int) : 5 * (μ m)^2 - (1 + (μ m)^2)^2 = -((μ m)^4 - 3 * (μ m)^2 + 1)` |
| `metallic_fourth_iff` | `(m : Int) (hm : 0 < m) : 5 * (1 + (μ m)^4) = 3 * (1 + (μ m)^2)^2 ↔ m = 1` |
| `ico_mixed_fourth` | `5 * φ^2 = (1 + φ^2)^2` |
| `ico_fourth` | `5 * (1 + φ^4) = 3 * (1 + φ^2)^2` |
| `ico_sixth_defect` | `7 * (1 + φ^6) - 3 * (1 + φ^2)^3 = ⟨-3, -4⟩` |
| `ico_sixth_fails` | `7 * (1 + φ^6) ≠ 3 * (1 + φ^2)^3` |

### Structures and definitions

| Declaration | Definition or role |
|---|---|
| `ZMu` | Two integer coordinates `a` and `b`, indexed by an integer `m`. Derives `DecidableEq`. |
| `ZPhi` | Abbreviation for `ZMu 1`. |
| `ZMu.pow` | Natural powers, starting at 1 and multiplying by the original element at each step. |
| `ZMu.norm` | Integer norm $a^2+mab-b^2$. |
| `μ` | Generator `⟨0, 1⟩` of `ZMu m`. |
| `φ` | The generator `μ 1` of `ZPhi`. |
| `ZPhi.N` | Golden integer norm $a^2+ab-b^2$. |
| `F` | Integer Fibonacci numbers indexed by naturals, starting at 0 and 1. |
| `r` | Rational ladder value $F_{k+2}/F_{k+1}$. |
| `s5` | Ring element $2\varphi-1$, which represents $\sqrt5$ in the positive embedding. |
| `c10` | The five cyclic odd couplings for the decagon, with values $6+2\sqrt5,6-2\sqrt5,1,6-2\sqrt5,6+2\sqrt5$. |
| `schur10` | The cleared cyclic Schur expression for $150S_{0k}$. |

Ten supporting instances in `ZMu` supply `Add`, `Neg`, `Sub`, `Mul`, `NatCast`, `IntCast`, `OfNat`, scalar multiplication `SMul Nat` and `SMul Int`, and `Pow` by naturals. The structure also supplies its constructor and coordinate projections.

## License

[MIT License](LICENSE).
