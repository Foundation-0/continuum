#!/usr/bin/env python3
"""Exact checks for the observer-capture reading of the double slit (see README.md here).

Pure int / fractions.Fraction arithmetic: no floats, no true-division operator, no math
import. The models are a two-path interferometer with a detector on one path. They are
algebraic models, not a laboratory experiment.

An observer can take two things from the wave on a path:
  amplitude  - it absorbs the particle with probability 1 - t^2 (t = 1: none taken);
  a record   - its state ends up depending on the path; the two states overlap by c
               (c = 1: no record; c = 0: a perfect record).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE.joinpath("capture_certificate.json")

ZERO = Fraction(0)
ONE = Fraction(1)
HALF = Fraction(1, 2)
QUARTER = Fraction(1, 4)


class CaptureError(Exception):
    """A check failed or an input was not as required."""


def require(cond: bool, message: str) -> None:
    if not cond:
        raise CaptureError(message)


def ratio(a: Fraction, b: Fraction) -> Fraction:
    """a divided by b, exactly, without the division operator."""
    require(b != 0, "ratio: zero denominator")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def text(x: Fraction) -> str:
    return str(Fraction(x))


# --------------------------------------------------------------- complex rationals

def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cabs2(a) -> Fraction:
    return a[0] * a[0] + a[1] * a[1]


IMAG = (ZERO, ONE)
REAL_ONE = (ONE, ZERO)


# --------------------------------------------------------------------- the ledger

def joint_state(t: Fraction, c: Fraction, s: Fraction):
    """Unnormalised amplitudes psi[path][detector axis] for the particles that arrive.

    The source feeds both paths equally. On path A the detector passes amplitude t and
    is left in the state (c, s); on path B it passes everything and is left in (1, 0).
    """
    require(ZERO <= t <= ONE, "joint_state: t must lie in [0, 1]")
    require(c * c + s * s == ONE, "joint_state: (c, s) must be a unit vector")
    return ((t * c, t * s), (ONE, ZERO))


def reduced_state(psi):
    """Particle's own state after the detector is left unread: rho[i][j] = sum_k psi_ik psi_jk."""
    return [[sum(psi[i][k] * psi[j][k] for k in range(2)) for j in range(2)] for i in range(2)]


def port_visibility(psi) -> Fraction:
    """Fringe contrast read at the screen: (I_max - I_min) / (I_max + I_min).

    I_max and I_min are the intensities with the two paths recombined in phase and out of
    phase, summed over what the detector holds.
    """
    bright = HALF * sum((psi[0][k] + psi[1][k]) ** 2 for k in range(2))
    dark = HALF * sum((psi[0][k] - psi[1][k]) ** 2 for k in range(2))
    return ratio(abs(bright - dark), bright + dark)                # refuses if nothing arrives


def ledger(t: Fraction, c: Fraction, s: Fraction, count_record: bool = True) -> dict:
    """Shares of the arriving wave: what still interferes, and what the observer took."""
    psi = joint_state(t, c, s)
    rho = reduced_state(psi)
    trace = rho[0][0] + rho[1][1]
    visibility = ratio(2 * abs(rho[0][1]), trace)
    predictability = ratio(abs(rho[0][0] - rho[1][1]), trace)
    det = rho[0][0] * rho[1][1] - rho[0][1] * rho[1][0]
    record_share = ratio(4 * det, trace * trace) if count_record else ZERO
    return {
        "t": t, "c": c,
        "throughput": HALF * trace,
        "visibility": visibility,
        "visibility_at_ports": port_visibility(psi),
        "wave_share": visibility * visibility,
        "amplitude_share": predictability * predictability,
        "record_share": record_share,
        "total": visibility * visibility + predictability * predictability + record_share,
    }


UNIT_VECTORS = ((ONE, ZERO), (Fraction(4, 5), Fraction(3, 5)), (Fraction(3, 5), Fraction(4, 5)),
                (Fraction(5, 13), Fraction(12, 13)), (ZERO, ONE))
TRANSMISSIONS = (ZERO, QUARTER, HALF, Fraction(3, 4), ONE)


def check_ledger() -> dict:
    rows = [ledger(t, c, s) for t in TRANSMISSIONS for c, s in UNIT_VECTORS]
    named = {
        "no observer": ledger(ONE, ONE, ZERO),
        "record only": ledger(ONE, Fraction(3, 5), Fraction(4, 5)),
        "amplitude only": ledger(HALF, ONE, ZERO),
        "both": ledger(HALF, Fraction(3, 5), Fraction(4, 5)),
        "one slit fully absorbed": ledger(ZERO, ONE, ZERO),
        "perfect record": ledger(ONE, ZERO, ONE),
    }
    return {
        "cases": len(rows),
        "shares_always_sum_to_one": all(row["total"] == ONE for row in rows),
        "screen_and_state_agree_on_visibility": all(
            row["visibility"] == row["visibility_at_ports"] for row in rows),
        "named": {name: {key: text(row[key]) for key in
                         ("throughput", "visibility", "wave_share", "amplitude_share", "record_share")}
                  for name, row in named.items()},
    }


# --------------------------------------------------------------------- the eraser

DIAGONAL = (("plus", (1, 1)), ("minus", (1, -1)))        # reading that gives the record back
ALONG_PATHS = (("first", (1, 0)), ("second", (0, 1)))     # reading that tells the path


def erase(t: Fraction, c: Fraction, s: Fraction, reading=DIAGONAL) -> dict:
    """Read the detector along two perpendicular axes and sort the arriving particles by the result."""
    psi = joint_state(t, c, s)
    arriving = sum(psi[i][k] * psi[i][k] for i in range(2) for k in range(2))
    sorted_results = {}
    summed_bright = ZERO
    summed_dark = ZERO
    for label, axis in reading:
        norm = Fraction(axis[0] * axis[0] + axis[1] * axis[1])
        amp_a = psi[0][0] * axis[0] + psi[0][1] * axis[1]
        amp_b = psi[1][0] * axis[0] + psi[1][1] * axis[1]
        bright = ratio(HALF * (amp_a + amp_b) ** 2, norm)
        dark = ratio(HALF * (amp_a - amp_b) ** 2, norm)
        summed_bright += bright
        summed_dark += dark
        sorted_results[label] = {
            "weight": ratio(bright + dark, arriving),
            "visibility": ratio(abs(bright - dark), bright + dark) if bright + dark != 0 else ZERO,
            "fringes_in_phase": bright >= dark,
        }
    unsorted_bright = HALF * sum((psi[0][k] + psi[1][k]) ** 2 for k in range(2))
    unsorted_dark = HALF * sum((psi[0][k] - psi[1][k]) ** 2 for k in range(2))
    return {
        "sorted": sorted_results,
        "sorting_leaves_the_unsorted_pattern_unchanged":
            summed_bright == unsorted_bright and summed_dark == unsorted_dark,
        "amplitude_share": ledger(t, c, s)["amplitude_share"],
    }


def check_eraser() -> dict:
    perfect_record = erase(ONE, ZERO, ONE)
    read_for_path = erase(ONE, ZERO, ONE, ALONG_PATHS)
    absorbed = erase(ZERO, ONE, ZERO)
    both = erase(HALF, ZERO, ONE)
    returned = [both["sorted"][k]["visibility"] ** 2 + both["amplitude_share"] for k in ("plus", "minus")]
    return {
        "perfect_record_sorted_visibilities": [text(perfect_record["sorted"][k]["visibility"])
                                               for k in ("plus", "minus")],
        "perfect_record_sorted_fringes_are_complementary":
            perfect_record["sorted"]["plus"]["fringes_in_phase"]
            != perfect_record["sorted"]["minus"]["fringes_in_phase"],
        "perfect_record_sorted_weights": [text(perfect_record["sorted"][k]["weight"]) for k in ("plus", "minus")],
        "perfect_record_read_for_the_path_sorted_visibilities": [
            text(read_for_path["sorted"][k]["visibility"]) for k in ("first", "second")],
        "absorbed_slit_sorted_visibilities": [text(absorbed["sorted"][k]["visibility"]) for k in ("plus", "minus")],
        "half_absorbed_perfect_record_sorted_visibilities": [text(both["sorted"][k]["visibility"])
                                                             for k in ("plus", "minus")],
        "record_share_returns_to_the_wave_and_amplitude_share_does_not":
            all(value == ONE for value in returned) and both["amplitude_share"] == Fraction(9, 25),
        "sorting_never_changes_the_unsorted_pattern": all(
            erase(t, c, s)["sorting_leaves_the_unsorted_pattern_unchanged"]
            for t in TRANSMISSIONS for c, s in UNIT_VECTORS),
    }


# ------------------------------------------------------- capture that did not happen

def splitter(a, b, phase=IMAG):
    """Balanced splitter acting on amplitudes (a, b), with the overall 1/sqrt(2) left out."""
    return (cadd(a, cmul(phase, b)), cadd(cmul(phase, a), b))


def interferometer(t: Fraction, phase=IMAG) -> dict:
    """Two balanced splitters in sequence, with an absorber of transmission t on the second path."""
    arm_a, arm_b = splitter(REAL_ONE, (ZERO, ZERO), phase)
    arm_b = cmul((t, ZERO), arm_b)
    out_dark, out_bright = splitter(arm_a, arm_b, phase)
    return {
        "dark_port": QUARTER * cabs2(out_dark),
        "bright_port": QUARTER * cabs2(out_bright),
        "absorbed": HALF * (ONE - t * t),
    }


def check_capture_that_did_not_happen() -> dict:
    rows = {text(t): interferometer(t) for t in TRANSMISSIONS}
    return {
        "probabilities_sum_to_one": all(sum(row.values()) == ONE for row in rows.values()),
        "no_absorber": {k: text(v) for k, v in rows["1"].items()},
        "full_absorber": {k: text(v) for k, v in rows["0"].items()},
        "dark_port_by_transmission": {t: text(row["dark_port"]) for t, row in rows.items()},
        "dark_port_is_quarter_of_one_minus_t_squared": all(
            row["dark_port"] == QUARTER * (ONE - Fraction(t)) ** 2 for t, row in rows.items()),
    }


# ------------------------------------------------------------ a record nobody reads

def check_unread_record() -> dict:
    """Random half-turn of phase on one path with probability q, the coin's value kept by no one."""
    rows = {}
    for q in (ZERO, Fraction(1, 10), QUARTER, HALF):
        coherence = HALF * (ONE - 2 * q)                    # rho_AB of the particle alone
        wave_share = (2 * coherence) ** 2
        missing = ONE - wave_share
        coin_record_share = 4 * (QUARTER - coherence * coherence)
        rows[text(q)] = {"wave_share": text(wave_share), "missing_share": text(missing),
                         "share_held_by_the_coin": text(coin_record_share),
                         "equal": missing == coin_record_share}
    return {"rows": rows, "missing_share_is_what_the_coin_holds": all(row["equal"] for row in rows.values())}


# ------------------------------------------------------------- a clock as observer

def clock_wave_share(cos_theta: Fraction, sin_theta: Fraction) -> Fraction:
    """A two-level clock rides both paths and ends with a phase difference theta between them.

    Its two final states overlap by (1 + exp(-i theta)) / 2; the wave share is that overlap squared.
    """
    require(cos_theta * cos_theta + sin_theta * sin_theta == ONE, "clock phase must lie on the unit circle")
    return cabs2((HALF * (ONE + cos_theta), -HALF * sin_theta))


def check_clock_as_observer() -> dict:
    rows = {}
    for cos_theta, sin_theta in ((ONE, ZERO), (Fraction(3, 5), Fraction(4, 5)), (ZERO, ONE),
                                 (Fraction(-7, 25), Fraction(24, 25)), (-ONE, ZERO)):
        wave_share = clock_wave_share(cos_theta, sin_theta)
        rows[text(cos_theta)] = {"wave_share": text(wave_share), "record_share": text(ONE - wave_share),
                                 "matches_half_angle": wave_share == HALF * (ONE + cos_theta)}
    return {
        "rows": rows,
        "wave_share_is_cos_squared_of_half_the_phase": all(row["matches_half_angle"] for row in rows.values()),
        "visibility_three_fifths_at_cos_minus_7_over_25": rows["-7/25"]["wave_share"] == "9/25",
    }


# ------------------------------------------------------------------------ assembly

def build() -> dict:
    results = {
        "OC-01_ledger": check_ledger(),
        "OC-02_eraser": check_eraser(),
        "OC-03_capture_that_did_not_happen": check_capture_that_did_not_happen(),
        "OC-04_unread_record": check_unread_record(),
        "OC-05_clock_as_observer": check_clock_as_observer(),
    }
    named = results["OC-01_ledger"]["named"]
    eraser = results["OC-02_eraser"]
    absent = results["OC-03_capture_that_did_not_happen"]
    verdicts = {
        "OC-01_wave_amplitude_and_record_shares_sum_to_one":
            results["OC-01_ledger"]["shares_always_sum_to_one"]
            and results["OC-01_ledger"]["screen_and_state_agree_on_visibility"]
            and results["OC-01_ledger"]["cases"] == 25
            and named["both"] == {"throughput": "5/8", "visibility": "12/25", "wave_share": "144/625",
                                  "amplitude_share": "9/25", "record_share": "256/625"}
            and named["record only"]["throughput"] == "1" and named["record only"]["wave_share"] == "9/25"
            and named["amplitude only"]["record_share"] == "0",
        "OC-02_a_record_can_be_given_back_and_absorbed_amplitude_cannot":
            eraser["perfect_record_sorted_visibilities"] == ["1", "1"]
            and eraser["perfect_record_sorted_weights"] == ["1/2", "1/2"]
            and eraser["perfect_record_sorted_fringes_are_complementary"]
            and eraser["perfect_record_read_for_the_path_sorted_visibilities"] == ["0", "0"]
            and eraser["absorbed_slit_sorted_visibilities"] == ["0", "0"]
            and eraser["record_share_returns_to_the_wave_and_amplitude_share_does_not"]
            and eraser["sorting_never_changes_the_unsorted_pattern"],
        "OC-03_possible_capture_changes_the_pattern_of_what_was_not_captured":
            absent["probabilities_sum_to_one"] and absent["dark_port_is_quarter_of_one_minus_t_squared"]
            and absent["no_absorber"] == {"dark_port": "0", "bright_port": "1", "absorbed": "0"}
            and absent["full_absorber"] == {"dark_port": "1/4", "bright_port": "1/4", "absorbed": "1/2"},
        "OC-04_lost_fringes_are_always_held_by_something":
            results["OC-04_unread_record"]["missing_share_is_what_the_coin_holds"],
        "OC-05_a_clock_carried_on_both_paths_is_an_observer":
            results["OC-05_clock_as_observer"]["wave_share_is_cos_squared_of_half_the_phase"]
            and results["OC-05_clock_as_observer"]["visibility_three_fifths_at_cos_minus_7_over_25"],
    }
    return {
        "schema": "FOUNDATION-0/CONTINUUM/OBSERVER-CAPTURE-DOUBLE-SLIT/1.0",
        "scope": "Exact algebraic models of a two-path interferometer. Not a laboratory result.",
        "arithmetic": "int and fractions.Fraction only",
        "results": results,
        "verdicts": {name: ("PASS" if ok else "FAIL") for name, ok in verdicts.items()},
    }


def canonical(payload: dict) -> bytes:
    body = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    digest = hashlib.sha256(body.encode("ascii")).hexdigest()
    return (json.dumps({"payload": payload, "payload_sha256": digest}, sort_keys=True, indent=2,
                       ensure_ascii=True) + "\n").encode("ascii")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Exact checks for the observer-capture reading of the double slit.")
    parser.add_argument("--check", action="store_true", help="recompute and compare with capture_certificate.json")
    args = parser.parse_args(argv)
    try:
        payload = build()
        failed = [name for name, verdict in payload["verdicts"].items() if verdict != "PASS"]
        require(not failed, "checks failed: " + ", ".join(failed))
        data = canonical(payload)
        if args.check:
            require(CERTIFICATE.read_bytes() == data, "capture_certificate.json differs from the recomputed certificate")
            print(f"PASS {len(payload['verdicts'])} checks; certificate matches byte for byte")
        else:
            CERTIFICATE.write_bytes(data)
            print(f"PASS {len(payload['verdicts'])} checks; wrote {CERTIFICATE.name}")
    except (CaptureError, OSError, ValueError) as exc:
        print(f"FAIL {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
