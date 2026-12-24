"""Independent checks of the motions with impacts (`WeakMotion`, `Steps`, `exists_weakMotion`).

The impulse of a step is found by trying every contact mode with a 3 x 3 linear solve for the velocities, not
from the formulas of the Lean files.
"""

import numpy as np
import pytest

G = 9.81
TOL = 1e-10


def impulse(m, r, l, mu, th, vel):
    """All impulses `(N, F, velocities)` that satisfy the laws of an inelastic impact at the angle `th`."""
    M = np.diag([m, m, m * r**2])
    t = np.array([1, 0, l * np.sin(th)])  # tangential velocity of the contact point
    n = np.array([0, 1, -l * np.cos(th)])  # its normal velocity
    out = []
    if n @ vel >= -TOL:
        out.append((0.0, 0.0, vel))
    inv = np.linalg.inv(M)
    for sgn in (-1, 1):  # sliding with friction F = sgn mu N
        d = inv @ (n + sgn * mu * t)
        if abs(n @ d) > TOL:
            N = -(n @ vel) / (n @ d)
            new = vel + N * d
            if N >= -TOL and -sgn * (t @ new) >= -TOL:
                out.append((N, sgn * mu * N, new))
    A = np.array([t, n])
    F, N = np.linalg.solve(A @ inv @ A.T, -A @ vel)
    if N >= -TOL and abs(F) <= mu * N + TOL:
        out.append((N, F, vel + inv @ (F * t + N * n)))
    return out


def run(par, state, T, h):
    """Time stepping; of several possible impulses the largest one is taken."""
    m, r, l, mu = par
    Y, th = state[:2]
    vel = np.array(state[2:], float)
    n = round(T / h)
    rows = np.empty((n, 7))
    for i in range(n):
        Y, th = Y + h * vel[1], th + h * vel[2]
        vel = vel - np.array([0, G * h, 0])
        N = F = 0.0
        if Y <= l * np.sin(th):
            sols = impulse(m, r, l, mu, th, vel)
            assert sols, "no impulse satisfies the laws"
            N, F, vel = max(sols, key=lambda s: s[0])
        rows[i] = Y, th, *vel, N, F
    return rows


def on_floor(par, th, om, u):
    l = par[2]
    return l * np.sin(th), th, u - l * np.sin(th) * om, l * np.cos(th) * om, om


ROD = (1.0, 1 / np.sqrt(3), 1.0, 2.0)
PARADOX = on_floor(ROD, np.arctan(2), 0.3, -1.0)


def coeff(par, th):
    _, r, l, mu = par
    return 1 + l**2 / r**2 * np.cos(th) * (np.cos(th) - mu * np.sin(th))


def test_impulse_always_exists():
    rng = np.random.default_rng(0)
    for _ in range(20000):
        par = (rng.uniform(0.2, 3), rng.uniform(0.1, 2), rng.uniform(0, 2), rng.uniform(0, 5))
        assert impulse(*par, rng.uniform(-np.pi, np.pi), rng.normal(size=3) * 3)


@pytest.mark.parametrize("seed", range(6))
def test_bounds_through_random_motions(seed):
    rng = np.random.default_rng(seed)
    par = (rng.uniform(0.5, 2), rng.uniform(0.3, 1), rng.uniform(0.5, 1.5), rng.uniform(0.5, 4))
    m, r, l, mu = par
    th = rng.uniform(0.2, np.pi - 0.2)
    state = (l * np.sin(th) + rng.uniform(0, 0.3), th, *rng.normal(size=3))
    T, h = 2.0, 5e-4
    s = run(par, state, T, h)
    t = h * np.arange(1, len(s) + 1)
    speed = np.sqrt(s[:, 2] ** 2 + s[:, 3] ** 2 + r**2 * s[:, 4] ** 2)
    start = np.sqrt(state[2] ** 2 + state[3] ** 2 + r**2 * state[4] ** 2)
    assert np.all(speed <= start + G * t + 1e-8)
    # the contact point sinks below the floor by O(h) only
    B = (start + G * T) * max(1, 1 / r)
    assert np.min(s[:, 0] - l * np.sin(s[:, 1])) >= -h * (B + l * B + l * B**2 * T)
    # Newton's and Euler's laws for the sums, up to O(h)
    N, F = s[:, 5], s[:, 6]
    assert m * (s[-1, 3] - state[3]) == pytest.approx(N.sum() - m * G * T, abs=1e-6)
    assert m * (s[-1, 2] - state[2]) == pytest.approx(F.sum(), abs=1e-6)
    moment = (l * (F * np.sin(s[:, 1]) - N * np.cos(s[:, 1]))).sum()
    assert m * r**2 * (s[-1, 4] - state[4]) == pytest.approx(moment, abs=1e-6)
    # Coulomb's law with the velocity after the step
    u = s[:, 2] + l * np.sin(s[:, 1]) * s[:, 4]
    assert np.all(np.abs(F) <= mu * N + 1e-9)
    assert np.allclose(F[u > 1e-6], -mu * N[u > 1e-6])
    assert np.allclose(F[u < -1e-6], mu * N[u < -1e-6])


def test_paradox_forces_an_impulse():
    """`WeakMotion.impulse_of_paradox`: the impulse does not vanish with the step length."""
    _, th, _, _, om = PARADOX
    l = ROD[2]
    assert coeff(ROD, th) < 0 < G - l * np.sin(th) * om**2
    total = []
    for h in (1e-3, 1e-4, 1e-5):
        s = run(ROD, PARADOX, 10 * h, h)
        total.append(s[:, 5].sum())
        u = s[-1, 2] + l * np.sin(s[-1, 1]) * s[-1, 4]
        assert u >= -1e-9
    # the limit is the impulse that stops the contact point without normal velocity
    m, r = ROD[:2]
    q = l**2 / r**2
    W = np.array([[1 + q * np.sin(th) ** 2, -q * np.sin(th) * np.cos(th)],
                  [-q * np.sin(th) * np.cos(th), 1 + q * np.cos(th) ** 2]]) / m
    N = np.linalg.solve(W, [1.0, 0.0])[1]
    assert N > 0.1
    assert abs(total[-1] - N) < 1e-3
    assert abs(total[-1] - N) < abs(total[0] - N)


def test_no_impulse_without_paradox():
    """The same state with little friction: the impulses vanish with the step length."""
    par = (*ROD[:3], 0.3)
    state = on_floor(par, np.arctan(2), 0.3, -1.0)
    big = [run(par, state, 0.01, h)[:, 5].max() for h in (1e-3, 1e-4, 1e-5)]
    assert big[1] < big[0] / 5 and big[2] < big[1] / 5


def test_converges_to_the_sliding_motion():
    """Away from the paradox the limit is the solution of the differential equation."""
    par = (1.0, 1 / np.sqrt(3), 1.0, 0.3)
    m, r, l, mu = par
    state = on_floor(par, 1.2, 0.3, -1.0)
    T, k = 0.2, 4000
    y = np.array([state[1], state[4]])

    def f(y):
        th, om = y
        N = m * (G - l * np.sin(th) * om**2) / coeff(par, th)
        return np.array([om, l * N * (mu * np.sin(th) - np.cos(th)) / (m * r**2)])

    for _ in range(k):
        a = f(y)
        y = y + T / k * f(y + T / k / 2 * a)
    err = [np.abs(run(par, state, T, h)[-1, [1, 4]] - y).max() for h in (1e-3, 1e-4)]
    assert err[1] < 1e-2 and err[1] < err[0] / 3
