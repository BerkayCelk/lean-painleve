"""Independent checks of the rigid body in space.

The accelerations come from Newton's and Euler's equations, solved as a linear system for a body of
point masses, not from the response map of the Lean files.
"""

import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "numerics"))
from rigid_body import (G, accelerations, brick, coeff_load, cone, force, frame, mu_min, response,
                        singular_directions, turn_rate)


def random_body(rng):
    """Mass, inertia about the centre of mass, and centre of mass relative to the contact."""
    k = rng.integers(4, 8)
    x = rng.normal(size=(k, 3)) * rng.uniform(0.2, 1.5, size=3)
    m = rng.uniform(0.1, 1, k)
    M = m.sum()
    x -= m @ x / M
    J = sum(mi * ((xi @ xi) * np.eye(3) - np.outer(xi, xi)) for mi, xi in zip(m, x, strict=True))
    return M, J, rng.normal(size=3) * rng.uniform(0.3, 1.5)


def test_eigenvalues():
    """`1 / m` is the smallest eigenvalue, with eigenvector `d`."""
    rng = np.random.default_rng(0)
    for _ in range(50):
        body = random_body(rng)
        S = response(body)
        assert np.allclose(S, S.T)
        assert np.linalg.eigvalsh(S)[0] == pytest.approx(1 / body[0])
        assert np.allclose(S @ body[2], body[2] / body[0])


def test_mu_min():
    """No orientation has the paradox below `mu_min`, and one has it at `mu_min`."""
    rng = np.random.default_rng(1)
    for _ in range(60):
        body = random_body(rng)
        S, f = response(body), mu_min(body)
        N = rng.normal(size=(4000, 3))
        N /= np.linalg.norm(N, axis=1)[:, None]
        a = np.einsum("ij,jk,ik->i", N, S, N)
        k = np.sqrt(((N @ S) ** 2).sum(1) - a**2)
        assert (a / k).min() >= f * (1 - 1e-9)
        ev, V = np.linalg.eigh(S)
        n0 = (np.sqrt(ev[2]) * V[:, 0] + np.sqrt(ev[0]) * V[:, 2]) / np.sqrt(ev[0] + ev[2])
        a, k, *_ = frame(body, n0)
        assert a / k == pytest.approx(f)


def test_uniform_rod_limit():
    """A thin rod gives Painleve's 4/3."""
    body = 1.0, np.diag([1 / 3, 1 / 3, 1e-9]), np.array([0, 0, 1.0])
    assert mu_min(body) == pytest.approx(4 / 3)


def test_examples():
    """The values quoted in the fifth paper."""
    assert mu_min(brick(1, 1, 1)) == pytest.approx(2 * np.sqrt(22) / 9)
    assert mu_min(cone(1e-6)) == pytest.approx(8 / 15)
    lam = np.linalg.eigvalsh(response(brick(1, 1, 1)))
    assert lam[1] == pytest.approx(lam[2])


def test_rod_like_only_attracts():
    rng = np.random.default_rng(2)
    seen = 0
    for _ in range(300):
        M, i1, i3 = rng.uniform(0.2, 2, 3)
        d = np.array([0, 0, rng.uniform(0.3, 2)])
        body = M, np.diag([i1, i1, i3]), d
        n = rng.normal(size=3)
        n /= np.linalg.norm(n)
        mu = mu_min(body) * rng.uniform(1.01, 4)
        lam = np.linalg.norm(response(body), 2)
        for v in singular_directions(body, mu, n):
            v = v * rng.uniform(0.5, 2)
            s = np.linalg.norm(v)
            w = d - (d @ n) * n - (d @ v) / s**2 * v
            formula = mu / s * lam * (lam - 1 / M) / (d @ d) * (w @ w)
            assert turn_rate(body, mu, n, v) == pytest.approx(formula, rel=1e-4, abs=1e-6)
            assert formula > 0
            seen += 1
    assert seen > 50


def test_general_body_has_both_kinds():
    """Slightly above `mu_min`, close to the plane of the outer axes."""
    rng = np.random.default_rng(3)
    for _ in range(25):
        body = random_body(rng)
        ev, V = np.linalg.eigh(response(body))
        mu = 1.02 * mu_min(body)
        signs = set()
        n0 = np.sqrt(ev[2]) * V[:, 0] + np.sqrt(ev[0]) * V[:, 2]
        for eps in np.geomspace(1e-3, 1, 12):
            # move towards the first axis until the local threshold is `mu`
            def normal(s, eps=eps):
                n = n0 + eps * V[:, 1] + s * V[:, 0]
                return n / np.linalg.norm(n)

            def gap(s):
                a, k, *_ = frame(body, normal(s))
                return a - mu * k * (1 - 1e-6)

            lo, hi = 0.0, 1e3
            if gap(lo) >= 0:
                continue
            for _ in range(80):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if gap(mid) < 0 else (lo, mid)
            for v in singular_directions(body, mu, normal(lo)):
                signs.add(np.sign(turn_rate(body, mu, normal(lo), v)))
        assert {1.0, -1.0} <= signs


def test_diverging_motion():
    """A generic body slides into an unbounded normal force that grows like `1 / sqrt(T - t)`, while
    the constraints hold and the energy falls."""
    rng = np.random.default_rng(4)
    done = 0
    while done < 2:
        body = random_body(rng)
        M, J, d = body
        mu = 1.3 * mu_min(body)
        ev, V = np.linalg.eigh(response(body))
        n = np.sqrt(ev[2]) * V[:, 0] + np.sqrt(ev[0]) * V[:, 2] + 0.2 * V[:, 1]
        n /= np.linalg.norm(n) * np.sign(n @ d)
        dirs = [v for v in singular_directions(body, mu, n) if turn_rate(body, mu, n, v) > 0.1]
        if not dirs:
            continue
        # start with a small positive coefficient
        a, k, u, _ = frame(body, n)
        v = 3 * (dirs[0] - 1e-3 * (u - (u @ dirs[0]) * dirs[0]))
        x = np.concatenate([n, np.zeros(3), v])

        def rhs(x):
            n, w, v = x[:3], x[3:6], x[6:]
            p, b = coeff_load(body, mu, n, w, v)
            N = -b / p
            al, A = accelerations(body, n, w, N * force(mu, n, v))
            return np.concatenate([np.cross(n, w), al, A + np.cross(v, w)]), N, p

        def energy(x):
            n, w, v = x[:3], x[3:6], x[6:]
            V = v + np.cross(w, d)
            return M * V @ V + w @ J @ w + 2 * M * G * n @ d

        t, ts, Ns, E = 0.0, [], [], [energy(x)]
        assert rhs(x)[2] > 0
        while rhs(x)[1] < 1e5 and len(ts) < 6000:
            k1, N, p = rhs(x)
            ts.append(t)
            Ns.append(N)
            # `p` falls by at most a small part of itself in each step
            rate = abs(turn_rate(body, mu, x[:3], x[6:])) * N + 1
            h = 0.01 * p / rate
            x = x + h * rhs(x + h / 2 * k1)[0]
            t += h
            E.append(energy(x))
        assert Ns[-1] > 9e4
        assert abs(x[:3] @ x[:3] - 1) < 1e-6 and abs(x[:3] @ x[6:]) < 1e-5
        assert max(np.diff(E)) < 1e-9
        b = coeff_load(body, mu, x[:3], x[3:6], x[6:])[1]
        c = np.sqrt(-b / (2 * turn_rate(body, mu, x[:3], x[6:])))
        # the remaining time follows from the last value of the force
        T = ts[-1] + (c / Ns[-1]) ** 2
        i = np.searchsorted(Ns, 1e4)
        assert Ns[i] * np.sqrt(T - ts[i]) == pytest.approx(c, rel=0.02)
        # the slope of `1 / N ^ 2` gives the same constant without the end time
        slope = np.polyfit(np.array(ts[i:]) - ts[i], np.array(Ns[i:]) ** -2.0, 1)[0]
        assert slope == pytest.approx(-1 / c**2, rel=0.02)
        done += 1
