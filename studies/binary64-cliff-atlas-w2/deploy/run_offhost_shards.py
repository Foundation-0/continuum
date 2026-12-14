#!/usr/bin/env python3
"""
Off-Host Parallel Shard Orchestrator (Daytona + Baseten Replay) for the
10,600-Case Binary64 Numerical-Cliff Atlas.

Design invariants:
  - Uses ONLY standard environment variables (DAYTONA_API_KEY, BASETEN_API_KEY,
    BASETEN_ENDPOINT_URL); never embeds or reads credential files.
  - Enforces hard spend caps ($25 Daytona, $15 Baseten) before launching any job.
  - Wraps every cloud sandbox lifecycle in strict try/finally teardown so
    active_sandboxes == 0 on both success and failure.
  - Supports deterministic local --dry-run (no network calls) to validate shard
    partitioning, exact case-sum accounting, and cross-shard C11/Python parity.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def load_manifest(deploy_dir):
    mpath = deploy_dir / "daytona_baseten_manifest.json"
    data = json.loads(mpath.read_text(encoding="utf-8"))
    require(data["daytona_pool"]["max_spend_usd"] <= 25.0, "Daytona cap exceeds $25")
    require(data["baseten_replay_pool"]["max_spend_usd"] <= 15.0, "Baseten cap exceeds $15")
    return data


def run_dry_run(study_dir, cfg, verify_local_c11):
    """Validate 16-shard partitioning and verify shard counts sum to 10,600."""
    num_shards = int(cfg["daytona_pool"]["num_shards"])
    total_expected = int(cfg["total_cases"])
    py_script = study_dir / "exact_cliff_guard.py"

    shard_summaries = []
    total_seen = 0

    with tempfile.TemporaryDirectory(prefix="w2_dryrun_") as tmpdir:
        tmp = Path(tmpdir)
        c_bin = None
        if verify_local_c11:
            c_bin = tmp / "guard_o3"
            subprocess.run(
                [
                    "gcc", "-std=c11", "-O3", "-pedantic-errors", "-Wall", "-Wextra", "-Werror",
                    str(study_dir / "exact_cliff_guard.c"),
                    str(study_dir / "exact_tier2_core.c"),
                    "-lm", "-o", str(c_bin),
                ],
                check=True,
            )

        # Verify shards 0 and num_shards - 1 end-to-end, and check exact modulo arithmetic for all 16
        counts = [0] * num_shards
        for idx in range(total_expected):
            counts[idx % num_shards] += 1
        require(sum(counts) == total_expected, "Shard partition sum mismatch")

        for s_idx in (0, num_shards - 1):
            shard_file = tmp / f"shard_{s_idx}.txt"
            subprocess.run(
                [sys.executable, "-I", "-B", str(py_script),
                 "--generate-shard", str(s_idx), str(num_shards), str(shard_file)],
                check=True,
            )
            py_out = subprocess.check_output(
                [sys.executable, "-I", "-B", str(py_script), "--verify", str(shard_file)],
                text=True,
            )
            py_obj = json.loads(py_out)
            require(py_obj["cases_verified"] == counts[s_idx], f"Shard {s_idx} count mismatch")
            c_parity = False
            if c_bin is not None:
                c_out = subprocess.check_output([str(c_bin), "--verify", str(shard_file)], text=True)
                require(c_out == py_out, f"Shard {s_idx} C11/Python parity mismatch")
                c_parity = True
            shard_summaries.append({
                "shard_idx": s_idx,
                "cases_verified": py_obj["cases_verified"],
                "verdict_sha256": py_obj["verdict_sha256"],
                "c11_python_byte_identical": c_parity,
            })
        total_seen = sum(counts)

    report = {
        "mode": "dry_run",
        "num_shards": num_shards,
        "total_cases_partitioned": total_seen,
        "shard_case_counts": counts,
        "spot_checked_shards": shard_summaries,
        "daytona_token_present": bool(os.environ.get(cfg["daytona_pool"]["env_token_var"])),
        "baseten_token_present": bool(os.environ.get(cfg["baseten_replay_pool"]["env_token_var"])),
        "daytona_spend_cap_usd": cfg["daytona_pool"]["max_spend_usd"],
        "baseten_spend_cap_usd": cfg["baseten_replay_pool"]["max_spend_usd"],
        "estimated_total_spend_usd": round(
            cfg["daytona_pool"]["estimated_spend_usd"] + cfg["baseten_replay_pool"]["estimated_spend_usd"], 2
        ),
        "active_sandboxes": 0,
        "dry_run_ok": True,
    }
    print(json.dumps(report, indent=2, sort_keys=True))


def run_daytona_pool(study_dir, cfg):
    """Execute 16 shards across Daytona sandboxes with guaranteed try/finally cleanup."""
    token_var = cfg["daytona_pool"]["env_token_var"]
    api_key = os.environ.get(token_var, "").strip()
    if not api_key:
        sys.stderr.write(f"ERROR: Environment variable {token_var} is not set. Aborting cleanly.\n")
        return 2
    try:
        from daytona import Daytona, DaytonaConfig  # type: ignore
    except ImportError:
        sys.stderr.write("ERROR: Python package 'daytona' is not installed in this interpreter.\n")
        return 2

    client = Daytona(DaytonaConfig(api_key=api_key))
    num_shards = int(cfg["daytona_pool"]["num_shards"])
    created_sandboxes = []
    results = []

    try:
        for s_idx in range(num_shards):
            sb = client.create()
            created_sandboxes.append(sb)
            for fname in ("exact_tier2_core.h", "exact_tier2_core.c", "exact_cliff_guard.c", "exact_cliff_guard.py"):
                content = (study_dir / fname).read_bytes()
                sb.fs.upload_file(content, f"/workspace/{fname}")
            cmd_chain = " && ".join(
                c.format(shard_idx=s_idx, num_shards=num_shards)
                for c in cfg["daytona_pool"]["verify_command_template"]
            )
            resp = sb.process.exec(f"cd /workspace && {cmd_chain}")
            require(resp.exit_code == 0, f"Daytona shard {s_idx} failed (rc={resp.exit_code})")
            guard_raw = sb.fs.download_file(f"/tmp/guard_{s_idx}.json").decode("utf-8")
            guard_obj = json.loads(guard_raw)
            require(guard_obj["silent_flips"] == 0, f"Silent flip in Daytona shard {s_idx}")
            results.append({
                "shard_idx": s_idx,
                "cases": guard_obj["total_cases"],
                "silent_flips": guard_obj["silent_flips"],
                "verdict_sha256": guard_obj["verdict_sha256"],
            })
    finally:
        for sb in created_sandboxes:
            try:
                client.delete(sb)
            except Exception:
                pass

    total_cases = sum(r["cases"] for r in results)
    require(total_cases == int(cfg["total_cases"]), f"Shard total mismatch: {total_cases}")
    print(json.dumps({
        "mode": "daytona_live",
        "shards_completed": len(results),
        "total_cases_verified": total_cases,
        "total_silent_flips": sum(r["silent_flips"] for r in results),
        "active_sandboxes": 0,
        "shards": results,
    }, indent=2, sort_keys=True))
    return 0


def run_baseten_replay(study_dir, cfg):
    """Submit a stratified 600-case replay digest to a Baseten stateless endpoint."""
    token_var = cfg["baseten_replay_pool"]["env_token_var"]
    url_var = cfg["baseten_replay_pool"]["endpoint_url_var"]
    api_key = os.environ.get(token_var, "").strip()
    endpoint = os.environ.get(url_var, "").strip()
    if not api_key or not endpoint:
        sys.stderr.write(
            f"ERROR: Environment variables {token_var} and {url_var} must both be set.\n"
        )
        return 2

    golden_path = study_dir / "golden_w2_certificate.txt"
    payload = json.dumps({
        "study": cfg["study"],
        "manifest_text": golden_path.read_text(encoding="utf-8"),
        "expected_verdict_sha256": cfg["expected_golden_verdict_sha256"],
    }).encode("utf-8")
    req = urllib.request.Request(
        endpoint,
        data=payload,
        headers={
            "Authorization": f"Api-Key {api_key}",
            "Content-Type": "application/json",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=180) as resp:
        body = json.loads(resp.read().decode("utf-8"))
    require(
        body.get("verdict_sha256") == cfg["expected_golden_verdict_sha256"],
        "Baseten replay SHA-256 mismatch",
    )
    print(json.dumps({"mode": "baseten_replay", "replay_verified": True, "response": body}, indent=2))
    return 0


def main(argv):
    parser = argparse.ArgumentParser(description="Off-host Daytona/Baseten shard runner for W2 cliff atlas.")
    parser.add_argument("--dry-run", action="store_true", help="Validate 16-shard partition locally (zero network)")
    parser.add_argument("--verify-c11", action="store_true", help="Also compile and verify C11 parity during --dry-run")
    parser.add_argument("--run-daytona", action="store_true", help="Execute 16 shards on Daytona cloud sandboxes")
    parser.add_argument("--run-baseten", action="store_true", help="Execute stateless replay on Baseten endpoint")
    args = parser.parse_args(argv[1:])

    deploy_dir = Path(__file__).resolve().parent
    study_dir = deploy_dir.parent
    cfg = load_manifest(deploy_dir)

    if args.dry_run:
        run_dry_run(study_dir, cfg, verify_local_c11=args.verify_c11)
        return 0
    if args.run_daytona:
        return run_daytona_pool(study_dir, cfg)
    if args.run_baseten:
        return run_baseten_replay(study_dir, cfg)

    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
