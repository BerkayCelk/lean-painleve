"""Independent check of LeanPainleve/ArmFinite.lean and LeanPainleve/FiniteOnly.lean."""

import sys
from pathlib import Path

import numpy as np
import pytest
from scipy.integrate import solve_ivp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "numerics"))
from arm import MU0, coefficients, rates


def straight_state(tau):
    """The state of `arm_finite_force` for g = 1 and its rates by the formulas proved in Lean."""
    th, mu = np.arctan(tau), (16 + tau**2) / (15 * tau)
    s = 1 / np.sqrt(9 * np.sin(th))
    r1 = -63 / 25 * s * (16 - tau**2) / (15 * tau)
    r3 = -2 / 15 * tau * 63 / 25 * s
    return mu, np.array([th, th]), np.array([s, 3 * s]), r1, -3 * np.cos(th) * s**3, r3


def run(rhs, coeff_load, start, stop=1e-8):
    """Integrate until coeff = stop; return the end state and the forces along the way."""

    def singular(_, y):
        return coeff_load(y)[0] - stop

    singular.terminal = True
    sol = solve_ivp(rhs, (0, 5), start, method="LSODA", rtol=1e-10, atol=1e-13, events=singular)
    assert sol.status == 1
    force = [-load / coeff for coeff, load in map(coeff_load, sol.y.T)]
    return sol.y[:, -1], np.array(force)


@pytest.mark.parametrize("tau", [2.4, 3.0, 3.8])
def test_arm_rates(tau):
    mu, phi, w, r1, r2, r3 = straight_state(tau)
    coeff, load, _, free = coefficients(mu, *phi, *w)
    assert mu > MU0 and abs(coeff) < 1e-12 and abs(load) < 1e-12
    np.testing.assert_allclose(rates(mu, *phi, w), (r1, r3), rtol=1e-6)
    h = 1e-6
    up = coefficients(mu, *(phi + h * w), *(w + h * free[2:]))[1]
    lo = coefficients(mu, *(phi - h * w), *(w - h * free[2:]))[1]
    assert abs((up - lo) / (2 * h) - r2) < 1e-6
    assert r3 < r1 < 0 and r2 < 0


def test_arm_motions():
    """Motions that start with 0.8 and 1.2 times the limit force reach the singular set."""
    mu, phi, w, r1, r2, r3 = straight_state(3.0)
    force = r2 / (r3 - r1)
    response, free = coefficients(mu, *phi, *w)[2:]

    def coeff_load(y):
        return coefficients(mu, *y)[:2]

    def rhs(_, y):
        coeff, load, response, free = coefficients(mu, *y)
        return np.concatenate([y[2:], (free - load / coeff * response)[2:]])

    for factor in (0.8, 1.2):
        d = 1e-4
        start = np.concatenate([phi - d * w, w - d * free[2:]])
        coeff, load = coeff_load(start)
        start[2:] += (load + factor * force * coeff) / r3 * response[2:]
        coeff, load = coeff_load(start)
        assert coeff > 0 and abs(-load / coeff - factor * force) < 0.05 * force
        end, forces = run(rhs, coeff_load, start)
        assert abs(coeff_load(end)[1]) < 1e-6
        assert np.all(np.abs(forces / force - 1) < 0.25)


def test_exp_mechanism_motions():
    """Y = phi, K = exp(phi), X' = -(1 + exp phi)(2 + exp phi), g = 1: bounded force for each mu."""
    for mu in (0.1, 0.25, 0.4):
        phi, w = np.log(1 / mu - 2), np.sqrt(2)

        def coeff_load(y):
            e = np.exp(y[0])
            return 1 + (1 - mu * (1 + e) * (2 + e)) / e, -1 + y[1] ** 2 / 2

        def rhs(_, y):
            e = np.exp(y[0])
            coeff, load = coeff_load(y)
            return y[1], -(y[1] ** 2 / 2 - load / coeff * (1 - mu * (1 + e) * (2 + e)) / e)

        limit = w**2 / (2 * mu)
        start = np.array([phi - 1e-3, w])
        start[1] = np.sqrt(2 * (1 - 0.8 * limit * coeff_load(start)[0]))
        end, forces = run(rhs, coeff_load, start)
        assert abs(end[0] - phi) < 0.05 and abs(coeff_load(end)[1]) < 1e-6
        assert np.all(np.abs(forces / limit - 1) < 0.25)
