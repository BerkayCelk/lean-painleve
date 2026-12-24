"""Independent check of LeanPainleve/TwoLinkArm.lean with the model in `numerics/arm.py`."""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "numerics"))
from arm import MU0, TH0, coefficients, critical, jam_state


def lean_coeff(a, b):
    c = np.cos(a - b)
    num = 605 - 180 * c**2 + 405 * np.cos(2 * a) - 216 * np.sin(2 * a)
    num += -30 * np.cos(2 * b) + 16 * np.sin(2 * b)
    return 8 * num / (5 * (544 - 144 * c**2))


def test_coefficient_formula():
    rng = np.random.default_rng(0)
    for a, b in rng.uniform(-np.pi, np.pi, (200, 2)):
        assert abs(coefficients(MU0, a, b, 0, 0)[0] - lean_coeff(a, b)) < 1e-12
        assert lean_coeff(a, b) > -1e-12
    assert abs(lean_coeff(TH0, TH0)) < 1e-14


def test_second_derivative():
    h = 1e-3
    line = [lean_coeff(TH0 + 2 * s, TH0 + 27 * s) for s in (-h, 0, h)]
    assert abs((line[0] - 2 * line[1] + line[2]) / h**2 - 2664 / 5) < 2


def test_critical_coefficient():
    """The smallest pointwise coefficient on a grid of angles is 8/15, at the straight arm."""
    grid = TH0 + np.linspace(-np.pi / 2, np.pi / 2, 61)
    values = np.array([[critical(a, b) for b in grid] for a in grid])
    assert abs(values.min() - MU0) < 1e-12
    assert np.unravel_index(values.argmin(), values.shape) == (30, 30)


def test_diverging_motion():
    """At 1.02 * 8/15 a motion that starts next to a jam state has a diverging force."""
    from scipy.integrate import solve_ivp

    mu = 1.02 * MU0
    phi, w, r1, r3 = jam_state(mu)
    _, _, response, _ = coefficients(mu, *phi, *w)
    # start with coeff > 0, load < 0 and a large quotient
    start = np.concatenate([phi - 1e-7 * w, w + 1e-3 * np.sign(-r3) * -response[2:]])
    if coefficients(mu, *start)[1] > 0:
        start[2:] = w + 1e-3 * response[2:]
    coeff, load, *_ = coefficients(mu, *start)
    assert coeff > 0 > load

    def rhs(_, y):
        coeff, load, response, free = coefficients(mu, *y)
        acc = free - load / coeff * response
        return np.concatenate([y[2:], acc[2:]])

    def force(y):
        coeff, load, *_ = coefficients(mu, *y)
        return -load / coeff

    def singular(_, y):
        return coefficients(mu, *y)[0] - 1e-12

    singular.terminal = True
    sol = solve_ivp(rhs, (0, 1), start, method="LSODA", rtol=1e-10, atol=1e-13, events=singular)
    forces = [force(y) for y in sol.y.T]
    assert sol.t[-1] < 0.01
    assert forces[-1] > 30 * forces[0]
    assert np.max(np.abs(sol.y[:2].T - phi)) < 1e-3
