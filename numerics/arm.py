"""The arm of LeanPainleve/TwoLinkArm.lean, two uniform hinged rods, built without the formulas proved there.

The equations of motion come from the positions of the two rods, in the coordinates (x of the tip, height of
the tip, angle 1, angle 2). Units: mass of the lower rod, half its length, and g = 1.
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


def critical(a, b):
    """Friction coefficient at which slipCoeff vanishes in the configuration (a, b), or infinity."""
    p0 = coefficients(0.0, a, b, 0, 0)[0]
    slope = coefficients(1.0, a, b, 0, 0)[0] - p0
    return -p0 / slope if slope < 0 else np.inf


def rates(mu, a, b, w):
    """Rates of slipCoeff along w and of slipLoad per unit of normal force, up to sign."""
    d = 1e-6
    r1 = coefficients(mu, a + d * w[0], b + d * w[1], 0, 0)[0]
    r1 = (r1 - coefficients(mu, a - d * w[0], b - d * w[1], 0, 0)[0]) / (2 * d)
    resp = coefficients(mu, a, b, 0, 0)[2][2:]
    up = coefficients(mu, a, b, *(w - d * resp))[1]
    lo = coefficients(mu, a, b, *(w + d * resp))[1]
    return r1, (up - lo) / (2 * d)


def jam_state(mu, ratio=None):
    """A jam state on the line used in the proof: coeff = load = 0 and rate1 < rate3 < 0.

    With `ratio` the one with rate1 / rate3 close to this value.
    """
    from scipy.optimize import brentq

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
        r1, r3 = rates(mu, a, b, w)
        if r1 < 1.2 * r3 < -1e-3 and (ratio is None or r1 > ratio * r3):
            return np.array([a, b]), w, r1, r3
    raise AssertionError("no jam state found")
