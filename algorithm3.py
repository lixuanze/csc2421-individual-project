"""Run Algorithm 3 with dyadic interval experts on each size-bin and parity subsequence."""
from collections import Counter
from dataclasses import dataclass
from math import exp, isfinite, log, log1p, sqrt
import numpy as np

@dataclass
class RunStats:
    """Count physical rounds, groups, distinct experts, and expert updates in one run."""
    rounds: int
    groups: int
    experts: int = 0
    expert_updates: int = 0

@dataclass
class _Expert:
    point: np.ndarray
    rate: float
    log_weight: float = 0.0

def _vector(value, shape, name):
    v = np.asarray(value, dtype=float)
    if v.shape != shape or not np.isfinite(v).all():
        raise ValueError(f"{name} must be a finite vector of shape {shape}")
    return v

def _groups(fees, gradient_bound):
    """Partition physical rounds into blocks and record each block’s starting trade fraction."""
    horizon = len(fees) + 1
    fifth = horizon ** 0.2
    groups, blocks = [], []
    block_start, fraction = 0, 0.0
    for stop in range(1, horizon + 1):
        width = stop - block_start
        fee = fees[stop - 1] if stop < horizon else 0.0
        normalized_fee = float(fee) / gradient_bound
        if normalized_fee >= width:
            continue
        blocks.append((block_start, stop, fraction))
        cap = 1.0 if normalized_fee == 0 else min(1.0, fifth / normalized_fee,
                fifth * width ** 1.5 / (sqrt(horizon) * normalized_fee))
        fraction = min(1.0, fraction + cap)
        if fraction == 1.0:
            groups.append(blocks)
            blocks, fraction = [], 0.0
        block_start = stop
    return groups

class _Stream:
    """Learn targets on one size-bin and parity subsequence."""

    def __init__(self, length, start, diameter, project, stats):
        self.length = length
        self.start = start
        self.diameter = diameter
        self.project = project
        self.stats = stats
        self.time = 0
        self.pool = {}

    def _active_intervals(self):
        width = 1
        while width <= self.length:
            left = self.time // width * width
            if left + width <= self.length:
                yield left, width
            width *= 2

    def predict(self):
        self.active = []
        for key in self._active_intervals():
            if key not in self.pool:
                self.pool[key] = _Expert(self.start.copy(), 0.5 / sqrt(key[1]))
                self.stats.experts += 1
            self.active.append(self.pool[key])
        # All specialists have the same initial prior. Its common factor cancels.
        log_masses = [e.log_weight + log(e.rate) for e in self.active]
        largest = max(log_masses)
        masses = [exp(m - largest) for m in log_masses]
        total = sum(masses)
        self.target = self.start.copy()
        for e, mass in zip(self.active, masses):
            self.target += (mass / total) * (e.point - self.start)
        return self.target

    def update(self, v):
        for e in self.active:
            gain = float(np.dot(v, (self.target - e.point) / self.diameter))
            e.log_weight += log1p(e.rate * gain)
            step = (2 * e.rate * self.diameter) * v
            e.point = _vector(self.project(e.point - step), self.start.shape, "projection").copy()
        self.stats.expert_updates += len(self.active)
        self.time += 1

def run_dyadic(fees, start, diameter, gradient_bound, project, observe):
    """Play once, calling observe(t, x) for the gradient at each zero-based round, and return counts."""
    # fees[t] prices the move from round t to t+1. The initial decision is free.
    # start is feasible; project is Euclidean projection onto that set, in original units.
    # observe(t, x) returns a subgradient at x whose norm is at most gradient_bound.
    fees = np.asarray(fees, dtype=float)
    if fees.ndim != 1 or not np.isfinite(fees).all() or (fees < 0).any():
        raise ValueError("fees must contain the nonnegative finite prices for the T-1 transitions")
    if not (isfinite(diameter) and diameter > 0 and isfinite(gradient_bound) and gradient_bound > 0):
        raise ValueError("diameter and gradient_bound must be finite and positive")
    start = np.array(start, dtype=float, copy=True)
    if start.ndim != 1 or not start.size or not np.isfinite(start).all():
        raise ValueError("start must be a finite, nonempty feasible vector")
    horizon = len(fees) + 1
    groups = _groups(fees, gradient_bound)
    stats = RunStats(horizon, len(groups))
    lengths = [blocks[-1][1] - blocks[0][0] for blocks in groups] + [0]
    bins = [((2 * horizon) // (a + b)).bit_length() - 1 for a, b in zip(lengths, lengths[1:])]
    keys = [(k, j % 2) for j, k in enumerate(bins)]
    streams = {key: _Stream(n, start, diameter, project, stats) for key, n in Counter(keys).items()}

    previous_target = start
    previous_target_gradient = np.zeros_like(start)
    for j, blocks in enumerate(groups):
        target = streams[keys[j]].predict()
        old_target_gradient = np.zeros_like(start)
        new_target_gradient = np.zeros_like(start)
        for a, b, fraction in blocks:
            action = previous_target + fraction * (target - previous_target)
            block_gradient = np.zeros_like(start)
            for t in range(a, b):
                h = _vector(observe(t, action.copy()), start.shape, "observed gradient") / gradient_bound
                if np.linalg.norm(h) > 1 + 1e-12:
                    raise ValueError(f"gradient norm exceeds gradient_bound at round {t}")
                block_gradient += h
            old_target_gradient += (1 - fraction) * block_gradient
            new_target_gradient += fraction * block_gradient
        # The previous target receives feedback from both its own group and this group.
        if j > 0:
            tau = (2 * horizon) / (1 << bins[j - 1])
            streams[keys[j - 1]].update((previous_target_gradient + old_target_gradient) / tau)
        previous_target, previous_target_gradient = target, new_target_gradient
    tau = (2 * horizon) / (1 << bins[-1])
    streams[keys[-1]].update(previous_target_gradient / tau)
    return stats
