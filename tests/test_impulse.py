"""Compare one time step with contact impulses, from the raw equations, with `LeanPainleve/Impulse.lean`."""

import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "numerics"))
from painleve import ROD, mu_p


def steps(theta, omega, u, v, h, mu, r, m=1.0, l=1.0, g=1.0):
    """All solutions `(Lt, Ln, omega', u', v')` of one step, by trying every contact mode."""
    s, c = np.sin(theta), np.cos(theta)
    # unknowns Lt, Ln, omega', u', v'; Newton-Euler equations of the step
    rows = [[-1, 0, -m * l * s, m, 0], [0, -1, m * l * c, 0, m], [-l * s, l * c, m * r**2, 0, 0]]
    rhs = [m * (u + h * l * c * omega**2 - l * s * omega),
           m * (v + l * c * omega + h * l * s * omega**2) - h * m * g, m * r**2 * omega]
    modes = {"free": ([1, 0, 0, 0, 0], [0, 1, 0, 0, 0]), "stick": ([0, 0, 0, 1, 0], [0, 0, 0, 0, 1]),
             "left": ([1, -mu, 0, 0, 0], [0, 0, 0, 0, 1]), "right": ([1, mu, 0, 0, 0], [0, 0, 0, 0, 1])}
    found = []
    for name, extra in modes.items():
        x = np.linalg.solve(np.array([*rows, *extra], float), [*rhs, 0, 0])
        ok = {"free": x[4] >= 0, "stick": x[1] > 0 and abs(x[0]) <= mu * x[1],
              "left": x[1] > 0 and x[3] < 0, "right": x[1] > 0 and x[3] > 0}[name]
        if ok:
            found.append(x)
    return found


def energy(theta, omega, u, v, r):
    return ((u - np.sin(theta) * omega) ** 2 + (v + np.cos(theta) * omega) ** 2 + r**2 * omega**2) / 2


def test_every_step_has_a_solution():
    rng = np.random.default_rng(0)
    for _ in range(4000):
        theta, r, mu, h = rng.uniform(0.05, 1.5), rng.uniform(0.1, 2), rng.lognormal(0.5, 1), rng.lognormal(-2, 1)
        omega, u, v = rng.normal(size=3)
        found = steps(theta, omega, u, v, h, mu, r)
        assert found
        if v - h * (1 - np.sin(theta) * omega**2) < 0:
            assert len(found) == 1


@pytest.mark.parametrize("r", [0.2, ROD, 1.5])
def test_impulse_in_the_paradoxical_and_in_the_consistent_state(r):
    theta, u, omega, h = 1.0, -1.0, 0.3, 1e-7
    s, c, critical = np.sin(theta), np.cos(theta), mu_p(theta, r)
    (x,) = steps(theta, omega, u, 0, h, 1.2 * critical, r)
    assert x[1] == pytest.approx(s * c / (r**2 + 1), rel=1e-4)
    assert abs(x[3]) < 1e-9 and abs(x[4]) < 1e-9
    assert energy(theta, *x[2:], r) < energy(theta, omega, u, 0, r)
    (x,) = steps(theta, omega, u, 0, h, 0.8 * critical, r)
    b = 1 + c * (c - 0.8 * critical * s) / r**2
    assert x[1] / h == pytest.approx((1 - s * omega**2) / b, rel=1e-4)
