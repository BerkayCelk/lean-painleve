"""Independent checks of the extensions: rod in space, ladder, and compliant floor.

The accelerations are computed from Newton's law and the angular momentum in vector form, not from the
formulas of the Lean files.
"""

import itertools

import numpy as np
import pytest

G = 9.81


def rod_acceleration(u, du, vhat, N, m, r, l, mu):
    """Acceleration of the contact of a thin rod with unit vector `u` from the contact upwards."""
    R = np.array([-mu * N * vhat[0], -mu * N * vhat[1], N])
    ddu = -l * (R - (R @ u) * u) / (m * r**2) - (du @ du) * u
    return R / m - np.array([0, 0, G]) - l * ddu, ddu


def rod_state(th, ps, w):
    u = np.array([np.cos(th) * np.cos(ps), np.cos(th) * np.sin(ps), np.sin(th)])
    du = w[0] * np.array([-np.sin(th) * np.cos(ps), -np.sin(th) * np.sin(ps), np.cos(th)]) + w[
        1
    ] * np.cos(th) * np.array([-np.sin(ps), np.cos(ps), 0])
    return u, du


def slip_coeff(th, ps, v, m, r, l, mu):
    c = (v @ np.array([np.cos(ps), np.sin(ps)])) / np.linalg.norm(v)
    return (r**2 + l**2 * np.cos(th) ** 2 + mu * l**2 * np.sin(th) * np.cos(th) * c) / (m * r**2)


def turn_rate(th, ps, v, m, r, l, mu):
    n = np.linalg.norm(v)
    a = v @ np.array([np.cos(ps), np.sin(ps)]) / n
    b = v @ np.array([-np.sin(ps), np.cos(ps)]) / n
    s, c = np.sin(th), np.cos(th)
    return mu / n * (l**2 / (m * r**2)) ** 2 * s * c**2 * b**2 * (s - mu * c * a)


def test_rod_in_space_force_equation():
    rng = np.random.default_rng(0)
    for _ in range(200):
        th, ps = rng.uniform(-1.4, 1.4), rng.uniform(-3, 3)
        w, v = rng.normal(size=2), rng.normal(size=2)
        m, r, l, mu, N = rng.uniform(0.3, 3, size=5)
        u, du = rod_state(th, ps, w)
        a, _ = rod_acceleration(u, du, v / np.linalg.norm(v), N, m, r, l, mu)
        b = -G + l * np.sin(th) * (w[0] ** 2 + np.cos(th) ** 2 * w[1] ** 2)
        assert a[2] == pytest.approx(slip_coeff(th, ps, v, m, r, l, mu) * N + b)


def test_rod_in_space_turn_rate():
    """`-turnRate * N` is the part of the rate of `slipCoeff` that is proportional to `N`."""
    rng = np.random.default_rng(1)
    for _ in range(100):
        th, ps, v = rng.uniform(0.1, 1.4), rng.uniform(-3, 3), rng.normal(size=2)
        m, r, l, mu = rng.uniform(0.3, 3, size=4)
        u, du = rod_state(th, ps, np.zeros(2))
        vhat = v / np.linalg.norm(v)
        kick = (
            rod_acceleration(u, du, vhat, 1.0, m, r, l, mu)[0]
            - rod_acceleration(u, du, vhat, 0.0, m, r, l, mu)[0]
        )[:2]
        h = 1e-6
        rate = (
            slip_coeff(th, ps, v + h * kick, m, r, l, mu)
            - slip_coeff(th, ps, v - h * kick, m, r, l, mu)
        ) / (2 * h)
        assert rate == pytest.approx(-turn_rate(th, ps, v, m, r, l, mu), rel=1e-5, abs=1e-6)


def test_rod_in_space_force_diverges_between_the_critical_values():
    """At `1.05 μMin`, below the planar value `2/√3 μMin`, the force grows like `1/√(T-t)`."""
    m, l = 1.0, 1.0
    r = l / np.sqrt(3)
    mumin = 2 * r * np.sqrt(r**2 + l**2) / l**2
    mu = 1.05 * mumin
    th = np.arctan(np.sqrt(r**2 + l**2) / r)
    mup = (r**2 + l**2 * np.cos(th) ** 2) / (l**2 * np.sin(th) * np.cos(th))
    a = -mup / mu * (1 - 1e-4)
    v = np.array([a, np.sqrt(1 - a**2)])
    u, du = rod_state(th, 0.0, np.zeros(2))
    x, t, log = np.concatenate([u, du, v]), 0.0, []

    def force(x):
        u, du, v = x[:3], x[3:6], x[6:]
        vh = v / np.linalg.norm(v)
        a0 = rod_acceleration(u, du, vh, 0.0, m, r, l, mu)[0][2]
        p = rod_acceleration(u, du, vh, 1.0, m, r, l, mu)[0][2] - a0
        return p, -a0 / p

    def field(x):
        # time rescaled with p, so that the motion passes p = 0 regularly
        u, du, v = x[:3], x[3:6], x[6:]
        vh = v / np.linalg.norm(v)
        p, N = force(x)
        acc, ddu = rod_acceleration(u, du, vh, N, m, r, l, mu)
        return p * np.concatenate([du, ddu, acc[:2]]), p

    h = 2e-5
    for _ in range(20000):
        p, N = force(x)
        if p < 1e-5:
            break
        log.append((t, N, p))
        k1, p1 = field(x)
        k2, p2 = field(x + h / 2 * k1)
        x, t = x + h * k2, t + h * p2
    log = np.array(log)
    assert log[-1, 1] > 1e5
    T = log[-1, 0]
    v = x[6:]
    ps, th = np.arctan2(x[1], x[0]), np.arcsin(x[2])
    limit = np.sqrt(G / (2 * turn_rate(th, ps, v, m, r, l, mu)))
    i = np.searchsorted(-log[:, 2], -3e-4)
    assert log[i, 1] * np.sqrt(T - log[i, 0]) == pytest.approx(limit, rel=0.05)


def ladder_modes(th, om, mu1, mu2, m, r, l):
    """Number of consistent contact modes, solving Newton-Euler for each mode."""
    s, c, count = np.sin(th), np.cos(th), 0
    for floor, wall in itertools.product([0, 1], repeat=2):
        # unknowns ax, ay, alpha, N1, N2, a1, a2; torque from the moment arms
        A = np.zeros((7, 7))
        B = np.zeros(7)
        A[0, [0, 3, 4]] = m, mu1, -1
        A[1, [1, 3, 4]] = m, -1, -mu2
        B[1] = -m * G
        # counterclockwise torque x Fy - y Fx; the angle theta decreases counterclockwise
        A[2, 2] = m * r**2
        A[2, 3] = l * c * 1 - (-l * s) * (-mu1)
        A[2, 4] = (-l * c) * mu2 - (l * s) * 1
        A[3, [5, 1, 2]] = 1, -1, l * c
        B[3] = l * s * om**2
        A[4, [6, 0, 2]] = 1, -1, -l * s
        B[4] = l * c * om**2
        A[5, 5 if floor else 3] = 1
        A[6, 6 if wall else 4] = 1
        sol = np.linalg.solve(A, B)
        count += min(sol[3:]) >= -1e-9
    return count


def test_ladder_paradox():
    l, m = 1.0, 2.0
    r = l / np.sqrt(3)
    for mu1 in (1.34, 1.5, 1.66):
        assert ladder_modes(np.pi / 4, -0.01, mu1, 0.0, m, r, l) == 0
    for mu1 in (0.2, 1.0, 1.32):
        assert ladder_modes(np.pi / 4, -0.01, mu1, 0.0, m, r, l) == 1


def stop_time(k, m, r, l, mu, th, v):
    """Time until slip stops for a planar rod on a floor of stiffness `k`."""
    x = np.array([th, 0.0, v, 0.0, 0.0])

    def field(x):
        th, om, v, y, z = x
        N = k * max(0.0, -y)
        F = mu * N
        al = l * (F * np.sin(th) - N * np.cos(th)) / (m * r**2)
        ax = F / m + l * (al * np.sin(th) + om**2 * np.cos(th))
        ay = N / m - G - l * (al * np.cos(th) - om**2 * np.sin(th))
        return np.array([om, al, ax, z, ay])

    h, t = 0.02 / np.sqrt(k), 0.0  # resolves the growth rate of the penetration
    while x[2] < 0 and t < 5:
        k1 = field(x)
        k2 = field(x + h / 2 * k1)
        k3 = field(x + h / 2 * k2)
        k4 = field(x + h * k3)
        x, t = x + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4), t + h
    return t


def test_compliant_floor_stops_the_slip():
    m, l = 1.0, 1.0
    r = l / np.sqrt(3)
    times = [stop_time(k, m, r, l, 1.8, np.arctan(2), -1.0) for k in (1e4, 1e6, 1e8)]
    assert times[0] > times[1] > times[2]
    assert times[2] < 0.05
