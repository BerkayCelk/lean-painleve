"""Numerical solution of the contact problem of `LeanPainleve/Defs.lean`.

The solver works on the raw Newton-Euler equations and knows nothing about the threshold; the
closed forms proved in Lean are given separately, so that the two can be compared.
"""

import numpy as np


def solve_contact(theta, mu, omega, m=1.0, l=1.0, g=1.0):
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
    A[..., 2, 2], A[..., 2, 3], A[..., 2, 4] = m * l**2 / 3, l * c, -l * s
    A[..., 3, 4], A[..., 3, 3] = 1, -mu
    maintained, zero_force = A.copy(), A.copy()
    maintained[..., 4, 1] = 1
    zero_force[..., 4, 3] = 1
    N = np.linalg.solve(maintained, b[..., None])[..., 3, 0]
    a_n = np.linalg.solve(zero_force, b[..., None])[..., 1, 0]
    return N, N >= 0, a_n >= 0


def mu_p(theta):
    """Critical friction coefficient, `μP` in Lean."""
    return (1 / 3 + np.cos(theta) ** 2) / (np.sin(theta) * np.cos(theta))


def contact_force(theta, mu, omega, m=1.0, l=1.0, g=1.0):
    """Normal force of maintained contact, `contactForce` in Lean."""
    s, c = np.sin(theta), np.cos(theta)
    return m * (g - l * s * omega**2) / (1 + 3 * c**2 - 3 * mu * s * c)
