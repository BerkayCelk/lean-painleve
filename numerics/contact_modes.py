"""Accelerations and contact force in each contact mode, from the raw Newton-Euler equations."""

import numpy as np

MODES = ("free", "stick", "left", "right")


def forces(theta, omega, mode, mu, r):
    """`(a, a_n, alpha, N, F)` in a contact mode, with `m = l = g = 1`. Arrays are broadcast.

    `a`, `a_n` are the accelerations of the contact point along and normal to the floor.
    """
    s, c, square = np.sin(theta), np.cos(theta), np.square(omega)
    shape = np.broadcast_shapes(np.shape(s), np.shape(square))
    # unknowns a, a_n, alpha, N, F; three equations of motion and two of the mode
    matrix, rhs = np.zeros((*shape, 5, 5)), np.zeros((*shape, 5, 1))
    matrix[..., 0, 0] = matrix[..., 1, 1] = 1
    matrix[..., 0, 2], matrix[..., 0, 4] = -s, -1
    matrix[..., 1, 2], matrix[..., 1, 3] = c, -1
    matrix[..., 2, 2], matrix[..., 2, 3], matrix[..., 2, 4] = r**2, c, -s
    rhs[..., 0, 0], rhs[..., 1, 0] = c * square, s * square - 1
    if mode == "free":
        matrix[..., 3, 3] = matrix[..., 4, 4] = 1
    elif mode == "stick":
        matrix[..., 3, 0] = matrix[..., 4, 1] = 1
    else:
        matrix[..., 3, 1] = matrix[..., 4, 4] = 1
        matrix[..., 4, 3] = -mu if mode == "left" else mu
    return np.moveaxis(np.linalg.solve(matrix, rhs)[..., 0], -1, 0)


def admissible(theta, omega, u, mode, mu, r):
    """Whether the mode obeys the contact laws at one instant; `u` is the velocity along the floor."""
    a, a_n, _, N, F = forces(theta, omega, mode, mu, r)
    if mode == "free":
        return a_n >= 0
    if mode == "stick":
        return (u == 0) & (N >= 0) & (abs(F) <= mu * N)
    sign = -1 if mode == "left" else 1
    return (N >= 0) & ((sign * u > 0) | ((u == 0) & (sign * a > 0)))
