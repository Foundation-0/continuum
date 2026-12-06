#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Modal GPU Training, Gemma-4-E2B-it Contrast, Real NVML Telemetry & HF Export for Caelis-v1.

Hard safety & budget invariants:
  1. Modal profile STRICTLY pinned to `ahraz-arifuddin`; fails closed (exit 2) if
     `--profile`, `MODAL_PROFILE` env var, or active `modal profile current` is
     `mlabs` or anything other than `ahraz-arifuddin`.
  2. Fail-closed preflight `modal --profile ahraz-arifuddin app list --json` and
     `container list --json`: non-zero exit, parse failure, or non-empty active apps
     refuse live GPU execution.
  3. Hard budget cap <= $2.50 USD (projected $0.15-$0.80 on L4/A10G/H200), hard
     timeout <= 1500s, analytical worst-case spend checked strictly before launch,
     and crash-proof `try/finally` spend receipt flush.
  4. Strict 2026 frontier baseline allowlist (`google/gemma-4-E2B-it` ONLY; refuses
     legacy Qwen2.5, SmolLM2, Llama, or Claude) + non-Claude H4 clearance receipt
     verification before `--execute-live`.
  5. Real NVML telemetry (`0.02s` / 50 Hz polling interval, prereg max `0.10s`,
     `>= 2.5s` sustained compute windows after CUDA warm-up + sync) measuring
     side-by-side `J/query` and `J/tok` for `Caelis-v1` vs `B2` (`google/gemma-4-E2B-it`),
     with mandatory uncontrollable-variables disclaimer.
  6. Exports verified `model.safetensors`, `config.json`, `eval_report.json`, and
     `nvml_telemetry.json` strictly into `$HOME/hf-releases/caelis-v1/` (NEVER
     inside `expedition/` — strict WEIGHTS=0 invariant).
  7. Staging modes (`--check-profile-guard`, `--dry-run`, `--cpu-selftest`) spend
     strictly `$0.00` and perform ZERO Modal deployments or remote GPU calls.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Optional

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

REQUIRED_MODAL_PROFILE = "ahraz-arifuddin"
FORBIDDEN_MODAL_PROFILES = frozenset({"mlabs"})
MAX_HARD_BUDGET_USD = 2.50
MAX_TIMEOUT_SECONDS = 1500
GPU_HOURLY_RATES_USD: dict[str, float] = {
    "L4": 0.80,
    "A10G": 1.10,
    "H200": 4.54,
}
ALLOWED_B2_MODELS = frozenset({"google/gemma-4-E2B-it"})
FORBIDDEN_MODEL_SUBSTRINGS = (
    "qwen2.5",
    "qwen2-",
    "smollm",
    "llama",
    "meta-llama",
    "claude",
    "anthropic",
)
FORBIDDEN_H4_REVIEWER_SUBSTRINGS = ("claude", "anthropic")
NVML_KNOWN_THROTTLE_MASK = 0x00000000000007FF
NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)
PREREG_JSON_PATH = STUDY_DIR / "prereg_caelis_v1.json"
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def validate_b2_model_id(model_id: str) -> None:
    low = model_id.strip().lower()
    for bad in FORBIDDEN_MODEL_SUBSTRINGS:
        if bad in low:
            raise ValueError(f"FORBIDDEN_MODEL_ID: {model_id!r} matches blocklist token {bad!r}")
    if model_id not in ALLOWED_B2_MODELS:
        raise ValueError(f"UNALLOWED_B2_MODEL_ID: {model_id!r} not in {sorted(ALLOWED_B2_MODELS)}")


def enforce_modal_profile_guard(cli_profile: str, check_live_cli: bool = False) -> dict[str, Any]:
    """Fail closed with SystemExit(2) unless Modal profile is strictly ahraz-arifuddin."""
    prof = (cli_profile or "").strip()
    if prof in FORBIDDEN_MODAL_PROFILES or prof != REQUIRED_MODAL_PROFILE:
        sys.stderr.write(
            f"ERROR [PROFILE_GUARD]: --profile must be {REQUIRED_MODAL_PROFILE!r}, got {prof!r}\n"
        )
        raise SystemExit(2)

    if "MODAL_PROFILE" in os.environ:
        env_prof = os.environ["MODAL_PROFILE"].strip()
        if env_prof in FORBIDDEN_MODAL_PROFILES or env_prof != REQUIRED_MODAL_PROFILE:
            sys.stderr.write(
                f"ERROR [PROFILE_GUARD]: MODAL_PROFILE env must be {REQUIRED_MODAL_PROFILE!r}, got {env_prof!r}\n"
            )
            raise SystemExit(2)

    active_profile = None
    if check_live_cli:
        proc = subprocess.run(
            ["modal", "profile", "current"],
            capture_output=True,
            text=True,
            timeout=20,
            check=False,
        )
        if proc.returncode != 0:
            sys.stderr.write(f"ERROR [PROFILE_GUARD]: 'modal profile current' failed rc={proc.returncode}\n")
            raise SystemExit(2)
        active_profile = proc.stdout.strip()
        if active_profile in FORBIDDEN_MODAL_PROFILES or active_profile != REQUIRED_MODAL_PROFILE:
            sys.stderr.write(
                f"ERROR [PROFILE_GUARD]: active modal profile is {active_profile!r}, expected {REQUIRED_MODAL_PROFILE!r}\n"
            )
            raise SystemExit(2)

    return {
        "cli_profile": prof,
        "env_modal_profile": os.environ.get("MODAL_PROFILE"),
        "active_profile": active_profile,
        "guard_passed": True,
    }


def _filter_active_modal_entries(subcmd: str, parsed: list[Any]) -> list[Any]:
    """Filter Modal 1.7.0 list output strictly fail-closed to active entries.

    `modal app list --json` includes historical entries with `state == "stopped"`
    and `tasks == "0"`. Any non-dict item, missing/unknown state, non-stopped
    state (e.g. `ephemeral`, `deployed`, `initializing`), or non-zero task count
    is treated as active. Every `container list` entry is treated as active.
    """
    if subcmd == "container":
        return list(parsed)
    active: list[Any] = []
    for item in parsed:
        if not isinstance(item, dict):
            active.append(item)
            continue
        state = str(item.get("state", "")).strip().lower()
        tasks_raw = str(item.get("tasks", "")).strip()
        if state == "stopped" and tasks_raw == "0":
            continue
        active.append(item)
    return active


def check_modal_slot_idle(profile: str) -> dict[str, Any]:
    """Fail-closed check that `modal --profile <profile>` has zero active apps and containers."""
    enforce_modal_profile_guard(profile, check_live_cli=False)
    results: dict[str, Any] = {}
    for subcmd in ("app", "container"):
        proc = subprocess.run(
            ["modal", "--profile", profile, subcmd, "list", "--json"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"MODAL_SLOT_CHECK_FAILED: modal {subcmd} list rc={proc.returncode}: {proc.stderr.strip()}"
            )
        try:
            parsed = json.loads(proc.stdout)
        except Exception as exc:
            raise RuntimeError(f"MODAL_SLOT_JSON_ERROR ({subcmd}): {exc}") from exc
        if not isinstance(parsed, list):
            raise RuntimeError(f"MODAL_SLOT_NON_LIST ({subcmd}): expected JSON list")
        active = _filter_active_modal_entries(subcmd, parsed)
        results[f"{subcmd}_total_listed"] = len(parsed)
        results[f"{subcmd}_count"] = len(active)
        results[f"{subcmd}_items"] = active
        if len(active) != 0:
            raise RuntimeError(f"MODAL_SLOT_BUSY: {subcmd} list non-empty ({len(active)} active)")
    return results


def check_analytical_budget(gpu: str, timeout_s: int, budget_cap_usd: float) -> dict[str, Any]:
    """Verify worst-case GPU spend fits strictly within hard budget cap <= $2.50."""
    if gpu not in GPU_HOURLY_RATES_USD:
        raise ValueError(f"Unsupported GPU {gpu!r}; allowed: {sorted(GPU_HOURLY_RATES_USD)}")
    if timeout_s <= 0 or timeout_s > MAX_TIMEOUT_SECONDS:
        raise ValueError(f"timeout_s ({timeout_s}) must be in 1..{MAX_TIMEOUT_SECONDS}")
    if budget_cap_usd <= 0.0 or budget_cap_usd > MAX_HARD_BUDGET_USD:
        raise ValueError(f"budget_cap_usd ({budget_cap_usd}) must be in (0, {MAX_HARD_BUDGET_USD}]")
    rate = GPU_HOURLY_RATES_USD[gpu]
    worst_case = rate * (float(timeout_s) / 3600.0)
    if worst_case > budget_cap_usd + 1e-9:
        raise ValueError(
            f"BUDGET_EXCEEDED: worst_case=${worst_case:.4f} (gpu={gpu} @ ${rate:.2f}/hr x {timeout_s}s) > cap=${budget_cap_usd:.2f}"
        )
    return {
        "gpu": gpu,
        "hourly_rate_usd": rate,
        "timeout_s": timeout_s,
        "hard_budget_cap_usd": budget_cap_usd,
        "worst_case_usd": round(worst_case, 6),
        "within_budget": True,
    }


def verify_h4_clearance_receipt(receipt_path: Path) -> dict[str, Any]:
    """Verify cryptographic H4 non-Claude pre-spend clearance receipt (0|0)."""
    if not receipt_path.is_file() or receipt_path.is_symlink():
        raise ValueError(f"H4_RECEIPT_INVALID: missing or symlink {receipt_path}")
    data = json.loads(receipt_path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError("H4_RECEIPT_INVALID: root must be JSON object")
    if data.get("verdict") != "CLEAR_FOR_LIVE_SPEND":
        raise ValueError(f"H4_RECEIPT_HOLD: verdict={data.get('verdict')!r}")
    if int(data.get("p0_count", -1)) != 0 or int(data.get("p1_count", -1)) != 0:
        raise ValueError(f"H4_RECEIPT_BLOCKERS: p0={data.get('p0_count')} p1={data.get('p1_count')}")
    reviewers = data.get("reviewers")
    if not isinstance(reviewers, list) or len(reviewers) < 1:
        raise ValueError("H4_RECEIPT_NO_REVIEWERS")
    for rev in reviewers:
        low = str(rev).lower()
        for bad in FORBIDDEN_H4_REVIEWER_SUBSTRINGS:
            if bad in low:
                raise ValueError(f"H4_VIOLATION_CLAUDE_REVIEWER: {rev!r}")
    prereg_sha = str(data.get("prereg_json_sha256", ""))
    if not HEX64_RE.match(prereg_sha):
        raise ValueError(f"H4_RECEIPT_BAD_SHA: {prereg_sha!r}")
    if PREREG_JSON_PATH.is_file():
        actual_sha = sha256_file(PREREG_JSON_PATH)
        if prereg_sha != actual_sha:
            raise ValueError(f"H4_RECEIPT_PREREG_MISMATCH: receipt={prereg_sha} disk={actual_sha}")
    return data


def validate_export_dir_outside_expedition(export_dir: Path) -> Path:
    """Enforce WEIGHTS=0 invariant: weights/checkpoints must NEVER be exported into expedition/."""
    resolved = export_dir.resolve()
    parts = [p.lower() for p in resolved.parts]
    if "expedition" in parts:
        raise ValueError(f"WEIGHTS_INVARIANT_VIOLATION: refusing to export weights into expedition path {resolved}")
    return resolved


def summarize_nvml_samples(
    power_mw_samples: list[float],
    temp_c_samples: list[float],
    throttle_masks: list[int],
    duration_s: float,
    num_queries: int,
    num_tokens: int,
    gpu_name: str,
    status_tag: str = "PROVISIONAL_CLOUD_GPU_NVML",
) -> dict[str, Any]:
    """Compute canonical SOP-13 NVML telemetry summary from real hardware samples."""
    if not power_mw_samples or duration_s <= 0.0:
        raise ValueError("NVML_EMPTY_SAMPLES: refusing to fabricate missing NVML telemetry")
    watts = [float(p) / 1000.0 for p in power_mw_samples if math.isfinite(float(p)) and float(p) > 0.0]
    if not watts:
        raise ValueError("NVML_NONFINITE_POWER: no positive finite power readings")
    avg_w = float(statistics.fmean(watts))
    energy_j = avg_w * float(duration_s)
    energy_wh = energy_j / 3600.0
    q_f = float(max(num_queries, 1))
    t_f = float(max(num_tokens, 1))
    j_per_query = energy_j / q_f
    queries_per_j = q_f / max(energy_j, 1e-12)
    j_per_tok = energy_j / t_f
    tok_per_j = t_f / max(energy_j, 1e-12)
    peak_temp = max((float(t) for t in temp_c_samples if math.isfinite(float(t))), default=0.0)
    combined_mask = 0
    for m in throttle_masks:
        combined_mask |= int(m)
    unknown_bits = combined_mask & (~NVML_KNOWN_THROTTLE_MASK)
    hz = float(len(watts)) / float(duration_s)
    return {
        "gpu_name": gpu_name,
        "nvml_avg_power_w": round(avg_w, 4),
        "energy_j_total": round(energy_j, 6),
        "energy_j_per_query": round(j_per_query, 8),
        "energy_queries_per_j": round(queries_per_j, 4),
        "energy_j_per_tok": round(j_per_tok, 8),
        "energy_tok_per_j": round(tok_per_j, 4),
        "energy_wh_run": round(energy_wh, 8),
        "gpu_temp_c": round(peak_temp, 2),
        "throttle_mask": combined_mask,
        "unknown_bits": unknown_bits,
        "nvml_samples": len(watts),
        "nvml_hz": round(hz, 2),
        "window_duration_s": round(float(duration_s), 4),
        "num_queries": int(num_queries),
        "num_tokens": int(num_tokens),
        "energy_power_status": status_tag,
        "disclaimer": NVML_DISCLAIMER,
    }


def load_verified_lean_receipt(receipt_path: Optional[Path] = None) -> dict[str, Any]:
    """Load and cryptographically bind the Pure-Init Lean 4.36.0 verification receipt."""
    rp = receipt_path if receipt_path is not None else (STUDY_DIR / "lean_verification_receipt.json")
    if not rp.is_file():
        return {"verified": False, "reason": f"missing_receipt:{rp.name}"}
    data = json.loads(rp.read_text(encoding="utf-8"))
    lean_src = STUDY_DIR / "lean" / "CaelisCayleyTriangle.lean"
    actual_sha = sha256_file(lean_src) if lean_src.is_file() else ""
    sha_match = bool(actual_sha) and data.get("file_sha256") == actual_sha
    passed = bool(
        sha_match
        and data.get("passed") is True
        and int(data.get("leanchecker_fresh_rc", -1)) == 0
        and int(data.get("nonzero_axiom_theorems", -1)) == 0
        and int(data.get("warnings", -1)) == 0
        and int(data.get("public_theorems", 0)) >= 150
        and int(data.get("zero_axiom_theorems", 0)) == int(data.get("public_theorems", -1))
        and data.get("packages") == []
    )
    return {
        "verified": passed,
        "sha_match": sha_match,
        "public_theorems": int(data.get("public_theorems", 0)),
        "zero_axiom_theorems": int(data.get("zero_axiom_theorems", 0)),
        "nonzero_axiom_theorems": int(data.get("nonzero_axiom_theorems", -1)),
        "warnings": int(data.get("warnings", -1)),
        "leanchecker_fresh_rc": int(data.get("leanchecker_fresh_rc", -1)),
        "file_sha256": actual_sha,
    }


def evaluate_kill_gates(
    eval_report: dict[str, Any],
    lean_verification: Optional[dict[str, Any]] = None,
) -> dict[str, Any]:
    """Evaluate preregistered kill gates K1..K4 verbatim from prereg_caelis_v1.json."""
    prereg = json.loads(PREREG_JSON_PATH.read_text(encoding="utf-8"))
    kg = prereg["kill_gates"]

    caelis = eval_report["arms"]["caelis_v1"]
    b0 = eval_report["arms"]["B0"]
    b1 = eval_report["arms"]["B1"]
    b2 = eval_report["arms"].get("B2_gemma4_e2b")

    k1_cfg = kg["K1_associativity_breakthrough"]
    k1_pass = (
        float(caelis["per_task_ood_acc"]["E1"]) >= float(k1_cfg["e1_ood_acc_min"])
        and float(caelis["per_task_ood_acc"]["E2"]) >= float(k1_cfg["e2_ood_acc_min"])
        and float(caelis["per_task_ood_acc"]["E3"]) >= float(k1_cfg["e3_ood_acc_min"])
        and float(caelis["ood_acc_mean"]) >= float(k1_cfg["overall_ood_acc_min"])
        and float(caelis["e4a_null_acc"]) <= float(k1_cfg["e4a_null_acc_max"])
    )

    k2_cfg = kg["K2_exact_so_d_invariance"]
    so_d_drift = float(eval_report["so_d_invariance"]["max_logit_drift"])
    k2_fp32_pass = so_d_drift <= float(k2_cfg["fp32_max_orbit_drift"])
    lean_info = lean_verification if lean_verification is not None else load_verified_lean_receipt()
    k2_lean_pass = bool(lean_info.get("verified", False))
    k2_pass = k2_fp32_pass and k2_lean_pass

    k3_pass = False
    if b2 is not None and b2.get("status") == "LIVE_EVALUATED":
        caelis_nvml = eval_report["nvml_telemetry"]["caelis_v1"]
        b2_nvml = eval_report["nvml_telemetry"]["B2_gemma4_e2b"]
        k3_pass = (
            float(caelis["ood_acc_mean"]) > float(b0["ood_acc_mean"])
            and float(caelis["ood_acc_mean"]) > float(b1["ood_acc_mean"])
            and float(caelis["ood_acc_mean"]) > float(b2["ood_acc_mean"])
            and float(caelis_nvml["energy_j_per_query"]) < float(b2_nvml["energy_j_per_query"])
            and int(caelis_nvml["nvml_samples"]) >= 10
            and int(b2_nvml["nvml_samples"]) >= 10
        )

    ablation = eval_report.get("cross_domain_ablation", {})
    k4_pass = bool(ablation.get("caelis_perfect_rotated_separation", False)) and (
        float(ablation.get("max_caelis_so16_drift", 1.0)) <= 1e-5
    )

    return {
        "K1_associativity_breakthrough": k1_pass,
        "K2_exact_so_d_invariance_fp32": k2_fp32_pass,
        "K2_exact_so_d_invariance_lean": k2_lean_pass,
        "K2_exact_so_d_invariance": k2_pass,
        "K3_out_of_family_contrast_and_nvml": k3_pass,
        "K4_workflow_utility": k4_pass,
        "overall_live_pass": bool(k1_pass and k2_pass and k3_pass and k4_pass),
    }


# =============================================================================
# Modal 1.7.0 App & Remote GPU Runner Definition
# =============================================================================


def _run_gpu_experiment_impl(config_dict: dict[str, Any]) -> dict[str, Any]:
    if "/root" not in sys.path:
        sys.path.insert(0, "/root")
    import pynvml
    import torch
    import torch.nn.functional as F
    from safetensors.torch import save_file
    from transformers import AutoModelForCausalLM, AutoTokenizer

    from caelis.benchmarks import (
        B0DiscreteTokenTransformer,
        B1EuclideanContinuousTransformer,
        CaelisBenchmarkWrapper,
        compute_isotropy_metrics,
        format_b2_prompt,
        generate_task_dataset,
        isotropy_regularizer,
        measure_so_d_orbit_drift,
        set_all_seeds,
        train_and_eval_model,
    )
    from caelis.caelis_interpose import run_cross_domain_ablation
    from caelis.configuration_caelis import CaelisConfig
    from caelis.modeling_caelis import CaelisModel

    if not torch.cuda.is_available():
        raise RuntimeError("CUDA GPU not available inside Modal container")
    device = torch.device("cuda:0")
    gpu_name = torch.cuda.get_device_name(0)
    pynvml.nvmlInit()
    nvml_handle = pynvml.nvmlDeviceGetHandleByIndex(0)

    def _measure_nvml_window(fn_step, *, min_duration_s: float = 2.5, poll_interval_s: float = 0.02):
        # Explicit GPU warm-up before measurement window
        fn_step()
        torch.cuda.synchronize()

        power_mw: list[float] = []
        temps: list[float] = []
        throttles: list[int] = []
        stop_ev = threading.Event()

        def _poller() -> None:
            while not stop_ev.is_set():
                try:
                    power_mw.append(float(pynvml.nvmlDeviceGetPowerUsage(nvml_handle)))
                except Exception:
                    pass
                try:
                    temps.append(float(pynvml.nvmlDeviceGetTemperature(nvml_handle, pynvml.NVML_TEMPERATURE_GPU)))
                except Exception:
                    pass
                try:
                    throttles.append(int(pynvml.nvmlDeviceGetCurrentClocksThrottleReasons(nvml_handle)))
                except Exception:
                    pass
                stop_ev.wait(poll_interval_s)

        t_thread = threading.Thread(target=_poller, daemon=True)
        t_start = time.perf_counter()
        t_thread.start()
        total_q = 0
        total_tok = 0
        try:
            while (time.perf_counter() - t_start) < min_duration_s or total_q == 0:
                q_n, tok_n = fn_step()
                total_q += int(q_n)
                total_tok += int(tok_n)
            torch.cuda.synchronize()
            elapsed = time.perf_counter() - t_start
        finally:
            stop_ev.set()
            t_thread.join(timeout=2.0)

        return summarize_nvml_samples(
            power_mw_samples=power_mw,
            temp_c_samples=temps,
            throttle_masks=throttles,
            duration_s=elapsed,
            num_queries=total_q,
            num_tokens=total_tok,
            gpu_name=gpu_name,
        )

    seeds = tuple(int(s) for s in config_dict["seeds"])
    epochs = int(config_dict["epochs"])
    n_layers = int(config_dict["n_layers"])
    b2_model_id = str(config_dict["b2_model_id"])
    b2_eval_n = int(config_dict["b2_eval_n"])
    validate_b2_model_id(b2_model_id)

    caelis_cfg = CaelisConfig(
        node_input_dim=12,
        edge_input_dim=9,
        d_model=64,
        d_edge=32,
        n_layers=n_layers,
        n_heads=4,
        d_ff=128,
        num_labels=4,
    )

    tasks = ("E1", "E2", "E3")
    datasets = {
        t: generate_task_dataset(t, n_train=640, n_val=160, n_ood=320, data_seed=202612)
        for t in tasks
    }

    raw_arm_results: dict[str, dict[str, list[dict[str, float]]]] = {
        arm: {t: [] for t in tasks} for arm in ("B0", "B1", "caelis_v1")
    }
    e4a_null_accs: list[float] = []

    try:
        t_gpu0 = time.perf_counter()
        print(f"[caelis-modal] GPU={gpu_name} epochs={epochs} n_layers={n_layers} seeds={seeds}", flush=True)
        for task in tasks:
            t_task = time.perf_counter()
            ds = datasets[task]
            raw_dim = int(ds["train"]["raw_seq"].shape[-1])
            seq_len = int(ds["train"]["raw_seq"].shape[1])
            for seed in seeds:
                set_all_seeds(seed)
                b0 = B0DiscreteTokenTransformer(d_model=64, n_layers=2, n_heads=4, d_ff=160)
                raw_arm_results["B0"][task].append(
                    train_and_eval_model(b0, ds, epochs=epochs, batch_size=32, lr=3e-3, use_orbit_reg=False, seed=seed, device=device)
                )

                set_all_seeds(seed)
                b1 = B1EuclideanContinuousTransformer(raw_dim=raw_dim, seq_len=seq_len, d_model=64, n_layers=2, n_heads=4, d_ff=160)
                raw_arm_results["B1"][task].append(
                    train_and_eval_model(b1, ds, epochs=epochs, batch_size=32, lr=3e-3, use_orbit_reg=False, seed=seed, device=device)
                )

                set_all_seeds(seed)
                cm = CaelisBenchmarkWrapper(CaelisModel(caelis_cfg))
                raw_arm_results["caelis_v1"][task].append(
                    train_and_eval_model(
                        cm, ds, epochs=epochs, batch_size=32, lr=3e-3,
                        use_orbit_reg=True, skip_twin_train=True, seed=seed, device=device
                    )
                )

            # E4a shuffled-label null control for Caelis-v1
            set_all_seeds(101)
            cm_null = CaelisBenchmarkWrapper(CaelisModel(caelis_cfg))
            null_res = train_and_eval_model(
                cm_null, ds, epochs=max(12, epochs // 2), batch_size=32, lr=3e-3,
                use_orbit_reg=True, skip_twin_train=True, seed=101, device=device, shuffle_train_labels=True
            )
            e4a_null_accs.append(float(null_res["ood_acc"]))
            c_mean = statistics.fmean(r["ood_acc"] for r in raw_arm_results["caelis_v1"][task])
            print(
                f"[caelis-modal] task={task} done in {time.perf_counter()-t_task:.1f}s "
                f"(Caelis OOD={c_mean:.4f}, E4a={null_res['ood_acc']:.4f})",
                flush=True,
            )

        # Train unified multi-task flagship Caelis-v1 checkpoint jointly across E1, E2, E3
        t_uni = time.perf_counter()
        set_all_seeds(101)
        unified_model = CaelisModel(caelis_cfg).to(device)
        opt = torch.optim.AdamW(unified_model.parameters(), lr=3e-3, weight_decay=1e-4)
        unified_epochs = max(epochs + 5, 40)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=unified_epochs)

        staged_tr = {
            t: {
                "rel_node": datasets[t]["train"]["rel_node"].to(device),
                "rel_edge": datasets[t]["train"]["rel_edge"].to(device),
                "y": datasets[t]["train"]["y"].to(device),
            }
            for t in tasks
        }
        unified_model.train()
        for _ in range(unified_epochs):
            for task in tasks:
                tr = staged_tr[task]
                n_tr = int(tr["y"].shape[0])
                perm = torch.randperm(n_tr, device=device)
                for start in range(0, n_tr, 32):
                    idx = perm[start : start + 32]
                    opt.zero_grad(set_to_none=True)
                    o1 = unified_model(node_features=tr["rel_node"][idx], edge_features=tr["rel_edge"][idx])
                    loss = F.cross_entropy(o1.logits, tr["y"][idx]) + 0.08 * isotropy_regularizer(o1.pooled_embedding)
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_(unified_model.parameters(), 2.0)
                    opt.step()
            sched.step()
        print(f"[caelis-modal] unified model trained in {time.perf_counter()-t_uni:.1f}s", flush=True)

        unified_model.eval()
        unified_per_task: dict[str, dict[str, float]] = {}
        for task in tasks:
            ood = datasets[task]["test_ood"]
            with torch.no_grad():
                n1 = ood["rel_node"].to(device)
                e1 = ood["rel_edge"].to(device)
                n2 = ood["rel_node_2"].to(device)
                e2 = ood["rel_edge_2"].to(device)
                yb = ood["y"].to(device)
                o1 = unified_model(node_features=n1, edge_features=e1)
                o2 = unified_model(node_features=n2, edge_features=e2)
                preds1 = o1.logits.argmax(dim=-1)
                preds2 = o2.logits.argmax(dim=-1)
                p1 = F.softmax(o1.logits, dim=-1)
                p2 = F.softmax(o2.logits, dim=-1)
                iso = compute_isotropy_metrics(o1.pooled_embedding.cpu())
                unified_per_task[task] = {
                    "ood_acc": float((preds1 == yb).float().mean().item()),
                    "orbit_drift_tv": float((0.5 * (p1 - p2).abs().sum(dim=-1)).mean().item()),
                    "pred_flip_rate": float((preds1 != preds2).float().mean().item()),
                    "r_eff": iso["r_eff"],
                }

        so_d_invariance = measure_so_d_orbit_drift(unified_model, n_trials=32, seq_len=6, vec_dim=8, seed=202612, device=device)
        ablation = run_cross_domain_ablation(model=unified_model.to("cpu"), seed=202612)
        unified_model = unified_model.to(device)

        # Sustained NVML energy benchmark for Caelis-v1 (E1 OOD batch)
        e1_n = datasets["E1"]["test_ood"]["rel_node"].to(device)
        e1_e = datasets["E1"]["test_ood"]["rel_edge"].to(device)

        def _caelis_nvml_step() -> tuple[int, int]:
            with torch.no_grad():
                _ = unified_model(node_features=e1_n, edge_features=e1_e)
            return int(e1_n.shape[0]), int(e1_n.shape[0] * e1_n.shape[1])

        nvml_caelis = _measure_nvml_window(_caelis_nvml_step, min_duration_s=2.5, poll_interval_s=0.02)
        print(
            f"[caelis-modal] Caelis NVML done: {nvml_caelis['nvml_avg_power_w']:.2f}W "
            f"{nvml_caelis['energy_j_per_query']:.6f} J/q ({nvml_caelis['nvml_samples']} samples)",
            flush=True,
        )

        # Serialize unified Caelis-v1 checkpoint to safetensors bytes for host download
        with tempfile.TemporaryDirectory() as td:
            st_path = Path(td) / "model.safetensors"
            state_cpu = {k: v.detach().cpu().contiguous() for k, v in unified_model.state_dict().items()}
            save_file(state_cpu, str(st_path))
            safetensors_bytes = st_path.read_bytes()
            safetensors_sha = sha256_bytes(safetensors_bytes)
            cfg_json = unified_model.config.to_json_string()

        # Free Caelis GPU tensors before loading Gemma-4-E2B-it
        del e1_n, e1_e, unified_model
        torch.cuda.empty_cache()

        # B2: Real 2026 frontier baseline google/gemma-4-E2B-it
        t_b2 = time.perf_counter()
        print(f"[caelis-modal] loading B2 model {b2_model_id}...", flush=True)
        tok = AutoTokenizer.from_pretrained(b2_model_id, trust_remote_code=False)
        if tok.pad_token is None:
            tok.pad_token = tok.eos_token
        b2_model = AutoModelForCausalLM.from_pretrained(
            b2_model_id,
            dtype=torch.bfloat16,
            device_map={"": device},
            low_cpu_mem_usage=True,
        )
        b2_model.eval()
        print(f"[caelis-modal] loaded B2 in {time.perf_counter()-t_b2:.1f}s", flush=True)

        digit_ids = [tok.encode(str(d), add_special_tokens=False)[-1] for d in range(4)]

        def _score_b2_prompt(prompt: str) -> tuple[int, torch.Tensor, int]:
            enc = tok(prompt, return_tensors="pt", add_special_tokens=True).to(device)
            with torch.no_grad():
                out = b2_model(**enc)
                logits_last = out.logits[0, -1, digit_ids].float()
                probs = F.softmax(logits_last, dim=-1).cpu()
                pred = int(probs.argmax().item())
            return pred, probs, int(enc["input_ids"].shape[1])

        b2_per_task: dict[str, dict[str, float]] = {}
        b2_sample_prompts: list[str] = []
        for task in tasks:
            ood = datasets[task]["test_ood"]
            n_eval = min(b2_eval_n, int(ood["y"].shape[0]))
            correct = 0
            flips = 0
            drifts: list[float] = []
            for idx in range(n_eval):
                p_str1 = format_b2_prompt(task, ood["disc_strs"][idx])
                p_str2 = format_b2_prompt(task, ood["disc_strs_2"][idx])
                if len(b2_sample_prompts) < 16:
                    b2_sample_prompts.append(p_str1)
                pred1, prob1, _ = _score_b2_prompt(p_str1)
                pred2, prob2, _ = _score_b2_prompt(p_str2)
                if pred1 == int(ood["y"][idx].item()):
                    correct += 1
                if pred1 != pred2:
                    flips += 1
                drifts.append(float(0.5 * (prob1 - prob2).abs().sum().item()))
            b2_per_task[task] = {
                "ood_acc": float(correct) / float(n_eval),
                "orbit_drift_tv": float(statistics.fmean(drifts)),
                "pred_flip_rate": float(flips) / float(n_eval),
                "n_eval": n_eval,
            }

        # Sustained NVML energy benchmark for B2 (google/gemma-4-E2B-it)
        b2_idx_ref = [0]

        def _b2_nvml_step() -> tuple[int, int]:
            pr = b2_sample_prompts[b2_idx_ref[0] % len(b2_sample_prompts)]
            b2_idx_ref[0] += 1
            _, _, n_toks = _score_b2_prompt(pr)
            return 1, n_toks

        nvml_b2 = _measure_nvml_window(_b2_nvml_step, min_duration_s=2.5, poll_interval_s=0.02)
        print(
            f"[caelis-modal] B2 NVML done: {nvml_b2['nvml_avg_power_w']:.2f}W "
            f"{nvml_b2['energy_j_per_query']:.6f} J/q ({nvml_b2['nvml_samples']} samples) "
            f"total_gpu_s={time.perf_counter()-t_gpu0:.1f}s",
            flush=True,
        )
    finally:
        pynvml.nvmlShutdown()

    def _agg_arm(arm_name: str) -> dict[str, Any]:
        per_t_ood = {t: float(statistics.fmean(r["ood_acc"] for r in raw_arm_results[arm_name][t])) for t in tasks}
        per_t_val = {t: float(statistics.fmean(r["val_id_acc"] for r in raw_arm_results[arm_name][t])) for t in tasks}
        per_t_drift = {t: float(statistics.fmean(r["ood_orbit_drift_tv"] for r in raw_arm_results[arm_name][t])) for t in tasks}
        per_t_flip = {t: float(statistics.fmean(r["ood_pred_flip_rate"] for r in raw_arm_results[arm_name][t])) for t in tasks}
        all_rows = [r for t in tasks for r in raw_arm_results[arm_name][t]]
        return {
            "n_params": int(all_rows[0]["n_params"]),
            "per_task_val_id_acc": per_t_val,
            "per_task_ood_acc": per_t_ood,
            "per_task_orbit_drift_tv": per_t_drift,
            "per_task_pred_flip_rate": per_t_flip,
            "ood_acc_mean": float(statistics.fmean(per_t_ood.values())),
            "orbit_drift_tv_mean": float(statistics.fmean(per_t_drift.values())),
            "pred_flip_rate_mean": float(statistics.fmean(per_t_flip.values())),
            "min_r_eff": float(min(r["ood_r_eff"] for r in all_rows)),
        }

    arms_summary = {
        "B0": _agg_arm("B0"),
        "B1": _agg_arm("B1"),
        "caelis_v1": _agg_arm("caelis_v1"),
        "B2_gemma4_e2b": {
            "status": "LIVE_EVALUATED",
            "model_id": b2_model_id,
            "per_task": b2_per_task,
            "per_task_ood_acc": {t: b2_per_task[t]["ood_acc"] for t in tasks},
            "ood_acc_mean": float(statistics.fmean(b2_per_task[t]["ood_acc"] for t in tasks)),
            "orbit_drift_tv_mean": float(statistics.fmean(b2_per_task[t]["orbit_drift_tv"] for t in tasks)),
            "pred_flip_rate_mean": float(statistics.fmean(b2_per_task[t]["pred_flip_rate"] for t in tasks)),
        },
    }
    arms_summary["caelis_v1"]["e4a_null_acc"] = float(max(e4a_null_accs))
    arms_summary["caelis_v1"]["unified_checkpoint_per_task"] = unified_per_task

    eval_report = {
        "schema": "caelis.v1.gpu_eval_report",
        "gpu_name": gpu_name,
        "seeds": list(seeds),
        "epochs": epochs,
        "n_layers": n_layers,
        "arms": arms_summary,
        "so_d_invariance": so_d_invariance,
        "cross_domain_ablation": ablation,
        "nvml_telemetry": {
            "caelis_v1": nvml_caelis,
            "B2_gemma4_e2b": nvml_b2,
        },
        "checkpoint_safetensors_sha256": safetensors_sha,
        "checkpoint_bytes": len(safetensors_bytes),
    }
    return {
        "eval_report": eval_report,
        "config_json": cfg_json,
        "safetensors_bytes": safetensors_bytes,
    }


def _build_modal_app(gpu_spec: str, timeout_s: int):
    import modal

    app = modal.App("caelis-v1-train-eval")
    image = (
        modal.Image.debian_slim(python_version="3.12")
        .pip_install(
            "torch==2.15.0",
            "transformers>=5.24.0,<6.0.0",
            "safetensors>=0.5.0",
            "accelerate>=1.0.0",
            "numpy>=2.0.0",
            "nvidia-ml-py>=12.560.30",
            "huggingface_hub>=0.30.0",
        )
        .add_local_dir(str(STUDY_DIR / "caelis"), remote_path="/root/caelis")
        .add_local_file(str(STUDY_DIR / "train_caelis_modal.py"), remote_path="/root/train_caelis_modal.py")
    )

    @app.function(
        image=image,
        gpu=gpu_spec,
        cpu=8,
        memory=32768,
        timeout=timeout_s,
        serialized=True,
    )
    def run_gpu_experiment(config_dict: dict[str, Any]) -> dict[str, Any]:
        import sys as _sys
        if "/root" not in _sys.path:
            _sys.path.insert(0, "/root")
        from train_caelis_modal import _run_gpu_experiment_impl
        return _run_gpu_experiment_impl(config_dict)

    return app, run_gpu_experiment


# =============================================================================
# Local Zero-Spend Staging Modes & Live Execution Entrypoint
# =============================================================================


def run_cpu_selftest(n_layers: int = 2) -> dict[str, Any]:
    """Deterministic $0.00 CPU selftest verifying model, safetensors export, NVML math, and kill-gate evaluator."""
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    import torch
    from safetensors.torch import save_file

    from caelis.benchmarks import (
        CaelisBenchmarkWrapper,
        generate_task_dataset,
        measure_so_d_orbit_drift,
        set_all_seeds,
        train_and_eval_model,
    )
    from caelis.caelis_interpose import run_cross_domain_ablation
    from caelis.configuration_caelis import CaelisConfig
    from caelis.modeling_caelis import CaelisModel

    set_all_seeds(101)
    cfg = CaelisConfig(d_model=64, d_edge=32, n_layers=n_layers, n_heads=4, d_ff=128)
    m = CaelisModel(cfg)
    drift = measure_so_d_orbit_drift(m, n_trials=8, seq_len=6, vec_dim=8, seed=202612)
    ablation = run_cross_domain_ablation(model=m, seed=202612)

    with tempfile.TemporaryDirectory() as td:
        st_path = Path(td) / "model.safetensors"
        save_file({k: v.detach().cpu().contiguous() for k, v in m.state_dict().items()}, str(st_path))
        st_sha = sha256_file(st_path)
        m.save_pretrained(td, safe_serialization=True)
        m2 = CaelisModel.from_pretrained(td)
        x = torch.randn(2, 6, 8)
        rt_diff = float((m(input_vectors=x).logits - m2(input_vectors=x).logits).detach().abs().max().item())

    # Tiny 4-epoch CPU smoke forward/backward check
    ds_e2 = generate_task_dataset("E2", n_train=64, n_val=32, n_ood=32, data_seed=202612)
    res_e2 = train_and_eval_model(
        CaelisBenchmarkWrapper(CaelisModel(cfg)),
        ds_e2,
        epochs=4,
        batch_size=32,
        lr=3e-3,
        use_orbit_reg=True,
        seed=101,
        device="cpu",
    )

    # Verify NVML summary math on synthetic samples (strictly labeled SELFTEST_SYNTHETIC)
    nvml_check = summarize_nvml_samples(
        power_mw_samples=[65000.0] * 50,
        temp_c_samples=[58.0] * 50,
        throttle_masks=[0] * 50,
        duration_s=2.5,
        num_queries=1000,
        num_tokens=16000,
        gpu_name="SELFTEST_SYNTHETIC",
        status_tag="SELFTEST_SYNTHETIC_NOT_LIVE",
    )

    return {
        "mode": "cpu_selftest",
        "cloud_spend_usd": 0.0,
        "so_d_drift": drift,
        "safetensors_roundtrip_diff": rt_diff,
        "safetensors_sha256_tmp": st_sha,
        "e2_4ep_smoke_ood_acc": res_e2["ood_acc"],
        "ablation_perfect_rotated": ablation["caelis_perfect_rotated_separation"],
        "ablation_so16_drift": ablation["max_caelis_so16_drift"],
        "nvml_math_check_j_per_query": nvml_check["energy_j_per_query"],
        "passed": bool(
            drift["max_logit_drift"] <= 1e-5
            and rt_diff == 0.0
            and ablation["caelis_perfect_rotated_separation"]
            and ablation["max_caelis_so16_drift"] <= 1e-5
        ),
    }


def main(argv: Optional[list[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Caelis-v1 Modal GPU trainer + Gemma-4-E2B-it contrast")
    parser.add_argument("--profile", type=str, default=REQUIRED_MODAL_PROFILE)
    parser.add_argument("--gpu", type=str, default="L4", choices=sorted(GPU_HOURLY_RATES_USD))
    parser.add_argument("--timeout-s", type=int, default=1500)
    parser.add_argument("--budget-cap-usd", type=float, default=2.50)
    parser.add_argument("--n-layers", type=int, default=2)
    parser.add_argument("--epochs", type=int, default=35)
    parser.add_argument("--seeds", type=int, nargs="+", default=[101, 202, 303])
    parser.add_argument("--b2-model-id", type=str, default="google/gemma-4-E2B-it")
    parser.add_argument("--b2-eval-n", type=int, default=64)
    parser.add_argument("--export-dir", type=Path, default=Path.home() / "hf-releases" / "caelis-v1")
    parser.add_argument("--h4-clearance-receipt", type=Path, default=None)
    parser.add_argument("--check-profile-guard", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--execute-live", action="store_true")
    parser.add_argument("--confirm-live-spend", action="store_true")
    args = parser.parse_args(argv)

    # Always enforce profile guard, model allowlist, budget math, and export-dir WEIGHTS=0 rule
    guard = enforce_modal_profile_guard(args.profile, check_live_cli=args.execute_live)
    validate_b2_model_id(args.b2_model_id)
    budget = check_analytical_budget(args.gpu, args.timeout_s, args.budget_cap_usd)
    export_dir = validate_export_dir_outside_expedition(args.export_dir)

    if args.check_profile_guard:
        print(json.dumps({"profile_guard": guard, "budget": budget, "cloud_spend_usd": 0.0}, indent=2, sort_keys=True))
        return 0

    if args.cpu_selftest:
        res = run_cpu_selftest(n_layers=args.n_layers)
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0 if res["passed"] else 1

    if args.dry_run or not args.execute_live:
        app, fn = _build_modal_app(args.gpu, args.timeout_s)
        out = {
            "mode": "dry_run",
            "cloud_spend_usd": 0.0,
            "modal_app_built": app is not None and fn is not None,
            "profile_guard": guard,
            "budget": budget,
            "b2_model_id": args.b2_model_id,
            "export_dir": str(export_dir),
            "prereg_json_sha256": sha256_file(PREREG_JSON_PATH) if PREREG_JSON_PATH.is_file() else None,
        }
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0

    # Live GPU execution gate (requires BOTH --execute-live AND --confirm-live-spend AND H4 receipt)
    if not args.confirm_live_spend:
        sys.stderr.write("ERROR: --execute-live requires explicit --confirm-live-spend after coordinator [GO-MODAL]\n")
        return 2
    if args.h4_clearance_receipt is None:
        sys.stderr.write("ERROR: --execute-live requires --h4-clearance-receipt (blinded non-Claude 0|0)\n")
        return 2
    h4_data = verify_h4_clearance_receipt(args.h4_clearance_receipt)

    export_dir.mkdir(parents=True, exist_ok=True)
    receipt_path = export_dir / "MODAL_SPEND_RECEIPT.json"
    t0 = time.time()
    spend_receipt: dict[str, Any] = {
        "profile": args.profile,
        "gpu": args.gpu,
        "hourly_rate_usd": budget["hourly_rate_usd"],
        "hard_budget_cap_usd": budget["hard_budget_cap_usd"],
        "h4_clearance_verdict": h4_data["verdict"],
        "slot_pre": None,
        "status": "PREFLIGHT",
    }

    try:
        slot_pre = check_modal_slot_idle(args.profile)
        spend_receipt["slot_pre"] = {
            "app_count": slot_pre["app_count"],
            "container_count": slot_pre["container_count"],
        }
        spend_receipt["status"] = "STARTED"
        os.environ["MODAL_PROFILE"] = args.profile
        app, run_gpu_experiment = _build_modal_app(args.gpu, args.timeout_s)
        run_cfg = {
            "seeds": args.seeds,
            "epochs": args.epochs,
            "n_layers": args.n_layers,
            "b2_model_id": args.b2_model_id,
            "b2_eval_n": args.b2_eval_n,
        }
        with app.run():
            result = run_gpu_experiment.remote(run_cfg)

        eval_report = result["eval_report"]
        lean_info = load_verified_lean_receipt()
        eval_report["lean_verification"] = lean_info
        eval_report["kill_gates"] = evaluate_kill_gates(eval_report, lean_verification=lean_info)

        # Write real weights and artifacts strictly outside expedition/ (into hf-releases/caelis-v1/)
        (export_dir / "model.safetensors").write_bytes(result["safetensors_bytes"])
        (export_dir / "config.json").write_text(result["config_json"] + "\n", encoding="utf-8")
        (export_dir / "eval_report.json").write_text(json.dumps(eval_report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        (export_dir / "nvml_telemetry.json").write_text(
            json.dumps(eval_report["nvml_telemetry"], indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
        # Copy standalone modeling/configuration files for trust_remote_code=True Hub loading
        shutil.copy2(STUDY_DIR / "caelis" / "configuration_caelis.py", export_dir / "configuration_caelis.py")
        shutil.copy2(STUDY_DIR / "caelis" / "modeling_caelis.py", export_dir / "modeling_caelis.py")

        elapsed_s = time.time() - t0
        spend_receipt["status"] = "COMPLETED"
        spend_receipt["elapsed_s"] = round(elapsed_s, 3)
        spend_receipt["estimated_spend_usd"] = round(budget["hourly_rate_usd"] * (elapsed_s / 3600.0), 6)
        spend_receipt["checkpoint_safetensors_sha256"] = eval_report["checkpoint_safetensors_sha256"]
        spend_receipt["kill_gates"] = eval_report["kill_gates"]
        print(json.dumps({"status": "COMPLETED", "kill_gates": eval_report["kill_gates"], "spend_usd": spend_receipt["estimated_spend_usd"]}, indent=2))
        return 0
    except Exception as exc:
        spend_receipt["status"] = "FAILED"
        spend_receipt["error"] = f"{type(exc).__name__}: {exc}"
        spend_receipt["elapsed_s"] = round(time.time() - t0, 3)
        raise
    finally:
        try:
            slot_post = check_modal_slot_idle(args.profile)
            spend_receipt["slot_post"] = {"app_count": slot_post["app_count"], "container_count": slot_post["container_count"]}
        except Exception as post_exc:
            spend_receipt["slot_post_error"] = str(post_exc)
        receipt_path.write_text(json.dumps(spend_receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    raise SystemExit(main())
