"""A rigid body in space that slides on one point.

A body is `(mass, inertia about the centre of mass, position of the centre of mass relative to the contact)` in the
body frame. The accelerations come from Newton's and Euler's equations, solved as a linear system, not from
the response map of the Lean files.
"""

import numpy as np

G = 9.81


def skew(d):
    return np.array([[0, -d[2], d[1]], [d[2], 0, -d[0]], [-d[1], d[0], 0]])


def accelerations(body, n, w, R, g=G):
    """Solve the six equations of motion for the angular acceleration and that of the contact."""
    M, J, d = body
    A = np.zeros((6, 6))
    A[:3, :3], A[:3, 3:] = -M * skew(d), M * np.eye(3)
    A[3:, :3] = J
    rhs = np.concatenate(
        [
            R - M * g * n - M * np.cross(w, np.cross(w, d)),
            -np.cross(d, R) - np.cross(w, J @ w),
        ]
    )
    s = np.linalg.solve(A, rhs)
    return s[:3], s[3:]


def force(mu, n, v):
    return n - mu * v / np.linalg.norm(v)


def coeff_load(body, mu, n, w, v):
    b = n @ accelerations(body, n, w, np.zeros(3))[1]
    return n @ accelerations(body, n, w, force(mu, n, v))[1] - b, b


def response(body):
    """Columns: acceleration of the contact caused by unit forces."""
    z = np.zeros(3)
    return np.array([accelerations(body, z, z, e, 0)[1] for e in np.eye(3)]).T


def mu_min(body):
    a, b = 1 / body[0], np.linalg.norm(response(body), 2)
    return 2 * np.sqrt(a * b) / (b - a)


def turn_rate(body, mu, n, v):
    """Minus the derivative of the coefficient along the velocity change caused by the force."""
    kick = response(body) @ force(mu, n, v)
    h, z = 1e-5, np.zeros(3)
    f = [coeff_load(body, mu, n, z, v + s * h * kick)[0] for s in (1, -1)]
    return -(f[0] - f[1]) / (2 * h)


def frame(body, n):
    c = response(body) @ n
    a = c @ n
    c = c - a * n
    k = np.linalg.norm(c)
    return a, k, c / k, np.cross(n, c / k)


def singular_directions(body, mu, n):
    a, k, u, e = frame(body, n)
    q = a / (mu * k)
    if q >= 1:
        return []
    return [q * u + s * np.sqrt(1 - q * q) * e for s in (1, -1)]


def brick(a, b, c):
    """Uniform brick of mass 1 that touches the floor with a corner."""
    inertia = np.diag([b * b + c * c, a * a + c * c, a * a + b * b]) / 12
    return 1.0, inertia, np.array([a, b, c]) / 2


def cone(radius, height=1.0):
    """Uniform cone of mass 1 that touches the floor with its apex."""
    side = 3 / 20 * (radius**2 + height**2 / 4)
    return 1.0, np.diag([side, side, 3 / 10 * radius**2]), np.array([0, 0, 0.75 * height])
