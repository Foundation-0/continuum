"""Pulsed-wave schedule engines: single-shot, forward, reversed, Strang, braided, chirped.

Supports recording full trajectories (X_0, X_1, ..., X_T) across pulse steps t = 0..T
for operator pairs, multi-operator wave trains, and time-varying chirped parameters.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, List, Sequence

import numpy as np

WaveOp = Callable[[np.ndarray, float], np.ndarray]


@dataclass(frozen=True)
class PulseStep:
    """Named pulse operator supporting fractional step scaling alpha in (0, 1]."""

    name: str
    apply_fn: WaveOp

    def __call__(self, x: np.ndarray, alpha: float = 1.0) -> np.ndarray:
        return self.apply_fn(x, alpha)


def run_single_shot(x0: np.ndarray, op: WaveOp, alpha: float = 1.0) -> List[np.ndarray]:
    """Return [X_0, op(X_0, alpha)]."""
    x_init = np.asarray(x0, dtype=np.float64).copy()
    return [x_init, op(x_init, alpha)]


def run_forward_pair(
    x0: np.ndarray, op1: WaveOp, op2: WaveOp, steps: int, dt: float = 1.0
) -> List[np.ndarray]:
    """Forward Lie-Trotter pulsed wave: X_{t+1} = op2(op1(X_t, dt), dt)."""
    if steps < 0:
        raise ValueError(f"steps must be >= 0, got {steps}")
    traj = [np.asarray(x0, dtype=np.float64).copy()]
    cur = traj[0]
    for _ in range(steps):
        cur = op2(op1(cur, dt), dt)
        traj.append(cur)
    return traj


def run_reversed_pair(
    x0: np.ndarray, op1: WaveOp, op2: WaveOp, steps: int, dt: float = 1.0
) -> List[np.ndarray]:
    """Reversed Lie-Trotter pulsed wave: X_{t+1} = op1(op2(X_t, dt), dt)."""
    return run_forward_pair(x0, op2, op1, steps=steps, dt=dt)


def run_strang_pair(
    x0: np.ndarray, op1: WaveOp, op2: WaveOp, steps: int, dt: float = 1.0
) -> List[np.ndarray]:
    """Symmetric Strang-split pulsed wave: X_{t+1} = op1(op2(op1(X_t, dt/2), dt), dt/2)."""
    if steps < 0:
        raise ValueError(f"steps must be >= 0, got {steps}")
    traj = [np.asarray(x0, dtype=np.float64).copy()]
    cur = traj[0]
    half = 0.5 * float(dt)
    for _ in range(steps):
        cur = op1(op2(op1(cur, half), dt), half)
        traj.append(cur)
    return traj


def run_braided_wave(
    x0: np.ndarray,
    ops: Sequence[WaveOp],
    steps: int,
    alpha_schedule: Sequence[float] | None = None,
) -> List[np.ndarray]:
    """Multi-operator braided wave train (with optional per-step damping/chirping alpha_t).

    Applies ops[0] -> ops[1] -> ... -> ops[m-1] sequentially at each pulse step t = 0..steps-1.
    """
    if steps < 0:
        raise ValueError(f"steps must be >= 0, got {steps}")
    if len(ops) == 0:
        raise ValueError("ops sequence must be non-empty")
    if alpha_schedule is not None and len(alpha_schedule) != steps:
        raise ValueError(
            f"alpha_schedule length {len(alpha_schedule)} must equal steps {steps}"
        )
    traj = [np.asarray(x0, dtype=np.float64).copy()]
    cur = traj[0]
    for t in range(steps):
        a_t = 1.0 if alpha_schedule is None else float(alpha_schedule[t])
        for op in ops:
            cur = op(cur, a_t)
        traj.append(cur)
    return traj
