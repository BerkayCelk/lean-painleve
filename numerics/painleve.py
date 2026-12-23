"""Numerical solution of the contact problem of `LeanPainleve/Defs.lean`.

The solver works on the raw Newton-Euler equations and knows nothing about the threshold; the
closed forms proved in Lean are given separately, so that the two can be compared.
"""

import numpy as np

ROD = 1 / np.sqrt(3)  # radius of gyration of the uniform rod, in units of l


def solve_contact(theta, mu, omega, m=1.0, r=ROD, l=1.0, g=1.0):
    """Solve both contact modes; the inputs broadcast.

    Returns `(N, contact_ok, liftoff_ok)`: the normal force of maintained contact, whether maintained
    contact (`a_n = 0`) is consistent, and whether zero contact force (`N = 0`) is consistent.
    """
    theta, mu, omega = np.broadcast_arrays(*np.atleast_1d(theta, mu, omega))
    s, c = np.sin(theta), np.cos(theta)
    # Unknowns (a, a_n, alpha, N, F); the last row selects the contact mode.
    A = np.zeros(theta.shape + (5, 5))
    b = np.zeros(theta.shape + (5,))
    A[..., 0, 0], A[..., 0, 2], A[..., 0, 4] = m, -m * l * s, -1
    b[..., 0] = m * l * c * omega**2
    A[..., 1, 1], A[..., 1, 2], A[..., 1, 3] = m, m * l * c, -1
    b[..., 1] = m * l * s * omega**2 - m * g
    A[..., 2, 2], A[..., 2, 3], A[..., 2, 4] = m * r**2, l * c, -l * s
    A[..., 3, 4], A[..., 3, 3] = 1, -mu
    maintained, zero_force = A.copy(), A.copy()
    maintained[..., 4, 1] = 1
    zero_force[..., 4, 3] = 1
    N = np.linalg.solve(maintained, b[..., None])[..., 3, 0]
    a_n = np.linalg.solve(zero_force, b[..., None])[..., 1, 0]
    return N, N >= 0, a_n >= 0


def mu_p(theta, r=ROD, l=1.0):
    """Critical friction coefficient, `μP` in Lean."""
    return (r**2 + l**2 * np.cos(theta) ** 2) / (l**2 * np.sin(theta) * np.cos(theta))


def mu_min(r=ROD, l=1.0):
    """Minimum of `mu_p` over the acute angles, `μMin` in Lean."""
    return 2 * r * np.sqrt(r**2 + l**2) / l**2


def theta_min(r=ROD, l=1.0):
    """Angle at which `mu_p` is smallest, `θMin` in Lean."""
    return np.arctan(np.sqrt(r**2 + l**2) / r)


def contact_force(theta, mu, omega, m=1.0, r=ROD, l=1.0, g=1.0):
    """Normal force of maintained contact, `contactForce` in Lean."""
    s, c = np.sin(theta), np.cos(theta)
    return m * (g - l * s * omega**2) / (1 + l**2 / r**2 * c * (c - mu * s))
