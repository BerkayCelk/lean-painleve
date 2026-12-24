"""Independent check of LeanPainleve/TwoLinkArm.lean.

The equations of motion are built from the positions of the two rods (not from the formulas in the
Lean file), in the coordinates (x of the tip, height of the tip, angle 1, angle 2).
"""

import numpy as np

M1, M2, J1, J2, G = 1.0, 4.0, 1 / 3, 4 / 3, 1.0
MU0, TH0 = 8 / 15, np.arctan(4)


def system(a, b, p, q):
    """Mass matrix and free terms for rods with centres u1 and 2 u1 + u2."""
    e1, e2 = np.array([1.0, 0]), np.array([0, 1.0])
    da, db = np.array([-np.sin(a), np.cos(a)]), np.array([-np.sin(b), np.cos(b)])
    ua, ub = np.array([np.cos(a), np.sin(a)]), np.array([np.cos(b), np.sin(b)])
    jac1 = np.column_stack([e1, e2, da, 0 * db])
    jac2 = np.column_stack([e1, e2, 2 * da, db])
    mass = M1 * jac1.T @ jac1 + M2 * jac2.T @ jac2 + np.diag([0, 0, J1, J2])
    bias1, bias2 = -ua * p**2, -2 * ua * p**2 - ub * q**2
    rhs = -M1 * jac1.T @ (bias1 + G * e2) - M2 * jac2.T @ (bias2 + G * e2)
    return mass, rhs


def coefficients(mu, a, b, p, q):
    """slipCoeff and slipLoad: normal acceleration of the tip = coeff * N + load."""
    mass, rhs = system(a, b, p, q)
    response = np.linalg.solve(mass, np.array([mu, 1, 0, 0]))
    free = np.linalg.solve(mass, rhs)
    return response[1], free[1], response, free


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


def jam_state(mu):
    """A jam state on the line used in the proof: coeff = load = 0 and rate1 < rate3 < 0."""
    from scipy.optimize import brentq

    def rates(a, b, w):
        d = 1e-6
        r1 = coefficients(mu, a + d * w[0], b + d * w[1], 0, 0)[0]
        r1 = (r1 - coefficients(mu, a - d * w[0], b - d * w[1], 0, 0)[0]) / (2 * d)
        resp = coefficients(mu, a, b, 0, 0)[2][2:]
        up = coefficients(mu, a, b, *(w - d * resp))[1]
        lo = coefficients(mu, a, b, *(w + d * resp))[1]
        return r1, (up - lo) / (2 * d)

    def shape(t):
        return TH0 - 2 * t, TH0 - 27 * t

    t = brentq(lambda t: coefficients(mu, *shape(t), 0, 0)[0], 1e-6, 0.03)
    a, b = shape(t)
    for sigma in np.linspace(-0.5, 0.5, 2001):
        w = np.array([2.0 + 27 * sigma, 27.0])
        load = coefficients(mu, a, b, *w)[1] + G
        if load <= 0:
            continue
        w = w * np.sqrt(G / load)
        r1, r3 = rates(a, b, w)
        if r1 < 1.2 * r3 < -1e-3:
            return np.array([a, b]), w, r1, r3
    raise AssertionError("no jam state found")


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
