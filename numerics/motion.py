"""Sliding motions in time, from the raw equations of `painleve.solve_contact`.

The integration uses neither the critical coefficient nor the force equation proved in Lean. The
critical coefficient `mu_crit` is given separately for the comparison.
"""

import numpy as np

from painleve import ROD, contact_force, mu_min, mu_p, solve_contact, theta_min


def mu_crit(r=ROD, l=1.0):
    """Critical friction coefficient for reaching the threshold, `μCrit` in Lean."""
    return 2 / np.sqrt(3) * mu_min(r, l)


def threshold_angle(mu, r=ROD, l=1.0):
    """Smaller angle at which `mu_p` equals `mu`, by bisection."""
    lo, hi = 1e-9, float(theta_min(r, l))
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mu_p(mid, r, l) > mu else (lo, mid)
    return (lo + hi) / 2


def slide(theta, omega, mu, r=ROD, l=1.0, g=1.0, stop=1e-6, path=False):
    """Follow motions in maintained contact until the force vanishes or the threshold is reached.

    `theta` and `omega` are arrays of initial states below the threshold angle. Classical Runge-Kutta
    steps in time; the step shrinks with the distance to the threshold angle. Returns a boolean
    array: `True` if the distance falls below `stop` with a positive force, `False` if the force
    vanishes first. With `path=True` the visited states and forces are returned as well.
    """
    end = threshold_angle(mu, r, l)
    state = np.array([theta, omega], dtype=float)
    reached = np.zeros(state.shape[1], dtype=bool)
    active = np.ones(state.shape[1], dtype=bool)
    visited = []

    def rate(y):
        force = solve_contact(y[0], mu, y[1], r=r, l=l, g=g)[0]
        spin = l * (mu * np.sin(y[0]) - np.cos(y[0])) * force / r**2  # moment balance, m = 1
        return np.array([y[1], spin]), force

    for _ in range(20_000):
        y = state[:, active]
        k1, force = rate(y)
        if path:
            full = np.full((3, state.shape[1]), np.nan)
            full[:, active] = [y[0], y[1], force]
            visited.append(full)
        near = end - y[0] < stop
        index = np.flatnonzero(active)
        reached[index[near & (force > 0)]] = True
        done = near | (force <= 0)
        active[index[done]] = False
        if not active.any():
            break
        y, k1 = y[:, ~done], k1[:, ~done]
        # small relative change of the distance to the threshold and of the velocity
        h = 0.02 * np.minimum((end - y[0]) / np.abs(y[1]), np.abs(y[1]) / (np.abs(k1[1]) + 1e-12))
        k2 = rate(y + h / 2 * k1)[0]
        k3 = rate(y + h / 2 * k2)[0]
        k4 = rate(y + h * k3)[0]
        state[:, active] = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    else:
        raise RuntimeError("motion did not end")
    return (reached, np.array(visited)) if path else reached


def initial_states(mu, count, r=ROD, l=1.0, g=1.0, seed=0):
    """Random states below the threshold angle in which gravity presses the contact point down."""
    rng = np.random.default_rng(seed)
    end = threshold_angle(mu, r, l)
    start = np.arctan(1 / mu)
    theta = start + (end - start) * rng.uniform(0.02, 0.98, count)
    omega = rng.uniform(0.05, 0.98, count) * np.sqrt(g / (l * np.sin(theta)))
    assert (contact_force(theta, mu, omega, r=r, l=l, g=g) > 0).all()
    return theta, omega
