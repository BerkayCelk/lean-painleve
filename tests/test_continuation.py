"""Check `exists_jump_and_motion` numerically: integrate each contact mode from the raw equations.

After the jump, at least one mode must obey all contact laws for a short time. The borderline states
between two modes are constructed on purpose, since random states never hit them.
"""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_impulse import steps  # also adds `numerics` to the path

from contact_modes import MODES, admissible, forces

TOL = 1e-10


def obeys_laws(theta, omega, u, mode, mu, r, time, n=20):
    x, h = np.array([theta, omega, u, 0.0, 0.0]), time / n

    def rate(x):
        a, a_n, alpha, _, _ = forces(x[0], x[1], mode, mu, r)
        return np.array([x[1], alpha, a, a_n, x[3]])

    for i in range(n + 1):
        _, _, _, N, F = forces(x[0], x[1], mode, mu, r)
        scale = TOL * (1 + abs(N) + abs(F))
        if N < -scale or abs(F) > mu * N + scale or x[4] < -TOL or N * x[4] > scale:
            return False
        if (x[2] < -TOL and abs(F - mu * N) > scale) or (x[2] > TOL and abs(F + mu * N) > scale):
            return False
        k1 = rate(x)
        k2 = rate(x + h / 2 * k1)
        k3 = rate(x + h / 2 * k2)
        x = x + h / 6 * (k1 + 2 * k2 + 2 * k3 + rate(x + h * k3))
    return True


def modes(theta, omega, u, mu, r):
    """Modes that obey all laws on some short time interval."""
    return {m for m in MODES if any(obeys_laws(theta, omega, u, m, mu, r, time) for time in (1e-2, 1e-3, 1e-4))}


def random_body(rng):
    return rng.uniform(0.05, 1.5), rng.uniform(0.2, 1.5), rng.lognormal(0.3, 0.8)


def test_random_states_can_be_continued():
    rng = np.random.default_rng(1)
    jumps = 0
    for i in range(400):
        theta, r, mu = random_body(rng)
        omega, u = rng.normal(size=2)
        if i % 3 == 0:
            u = 0.0
        if not modes(theta, omega, u, mu, r):
            # only a paradoxical state needs a jump, and the jump is an impulse step with h = 0
            assert u < 0 and 1 + np.cos(theta) * (np.cos(theta) - mu * np.sin(theta)) / r**2 <= 0
            _, impulse, omega, u, _ = max(steps(theta, omega, u, 0, 0, mu, r), key=lambda x: x[1])
            assert impulse > 1e-6 and abs(u) < 1e-9
            assert modes(theta, omega, 0.0, mu, r)
            jumps += 1
    assert jumps > 10


def test_borderline_states_can_be_continued():
    rng = np.random.default_rng(2)
    seen = {}
    for _ in range(1500):
        theta, r, mu = random_body(rng)
        mode, sign = ("left", "right")[rng.integers(2)], rng.choice([-1, 1])
        tau = mu if mode == "left" else -mu
        if 1 + np.cos(theta) * (np.cos(theta) - tau * np.sin(theta)) / r**2 < 0.05:
            continue
        # the tangential acceleration is affine in omega^2; find its zero
        a0, a1 = forces(theta, 0, mode, mu, r)[0], forces(theta, 1, mode, mu, r)[0]
        square = a0 / (a0 - a1)
        if not 0 < square < 1 / np.sin(theta):
            continue
        found = modes(theta, sign * np.sqrt(square), 0.0, mu, r)
        assert found & {"stick", mode}
        key = (mode, int(sign), "stick" in found)
        seen[key] = seen.get(key, 0) + 1
    # both outcomes occur, so the case distinction in the proof is needed
    assert {k[2] for k in seen} == {True, False}


def test_zero_pressure_can_be_continued():
    rng = np.random.default_rng(3)
    for _ in range(200):
        theta, r, mu = random_body(rng)
        omega = 1 / np.sqrt(np.sin(theta))
        for u in (0.0, 1.0):
            assert "free" in modes(theta, omega, u, mu, r)
            assert "right" in modes(theta, -omega, u, mu, r)
        # sliding to the left with omega < 0: sliding goes on where b > 0, else the jump leads to a motion
        b = 1 + np.cos(theta) * (np.cos(theta) - mu * np.sin(theta)) / r**2
        if b > 0.05:
            assert "left" in modes(theta, -omega, -1.0, mu, r)
        elif b <= 0:
            _, _, after, u, _ = max(steps(theta, -omega, -1.0, 0, 0, mu, r), key=lambda x: x[1])
            assert abs(u) < 1e-9 and modes(theta, after, 0.0, mu, r)


def test_modes_of_the_figure():
    """The instantaneous criteria behind `figures/modes.pdf` agree with the integration in time."""
    rng = np.random.default_rng(4)
    for i in range(150):
        theta, r, mu = random_body(rng)
        omega, u = rng.normal(), -float(i % 2)
        assert {m for m in MODES if admissible(theta, omega, u, m, mu, r)} == modes(theta, omega, u, mu, r)
