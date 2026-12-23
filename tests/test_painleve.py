"""Compare the raw numerical solution with the statements proved in Lean."""

import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "numerics"))
from painleve import ROD, contact_force, mu_min, mu_p, solve_contact, theta_min

SIZE = 200_000
L = 1.3
# slender, uniform rod, and mass concentrated far from the centre
RADII = [0.2 * L, ROD * L, 1.5 * L]


@pytest.fixture(params=RADII, ids=["r=0.2l", "rod", "r=1.5l"])
def case(request):
    rng = np.random.default_rng(0)
    body = dict(m=0.7, r=request.param, l=L, g=9.81)
    theta = rng.uniform(0.01, np.pi / 2 - 0.01, SIZE)
    threshold = mu_p(theta, body["r"], L)
    # Half of the samples lie within 20 % of the threshold.
    mu = np.where(rng.random(SIZE) < 0.5, rng.uniform(0, 3 * mu_min(body["r"], L), SIZE),
                  threshold * rng.uniform(0.8, 1.2, SIZE))
    # Rotation rates scaled so that slow and fast rotation both occur.
    omega = rng.uniform(-3, 3, SIZE) * np.sqrt(body["g"] / L)
    return theta, mu, omega, threshold, body


def test_classification(case):
    theta, mu, omega, threshold, body = case
    _, contact, zero_force = solve_contact(theta, mu, omega, **body)
    fast = L * np.sin(theta) * omega**2 > body["g"]
    above = mu > threshold
    for f in (False, True):
        for a in (False, True):
            assert np.count_nonzero((fast == f) & (above == a)) > 1000
    # unique contact, none, unique lift-off, two solutions
    np.testing.assert_array_equal(contact, fast == above)
    np.testing.assert_array_equal(zero_force, fast)


def test_contact_force(case):
    theta, mu, omega, _, body = case
    N, _, _ = solve_contact(theta, mu, omega, **body)
    np.testing.assert_allclose(N, contact_force(theta, mu, omega, **body), rtol=1e-6)


@pytest.mark.parametrize("r", RADII)
def test_threshold_minimum(r):
    theta = np.linspace(0.01, np.pi / 2 - 0.01, 200_001)
    values = mu_p(theta, r, L)
    assert values.min() >= mu_min(r, L) - 1e-12
    assert abs(values.min() - mu_min(r, L)) < 1e-8
    assert abs(theta[values.argmin()] - theta_min(r, L)) < 1e-4


def test_uniform_rod():
    assert abs(mu_min() - 4 / 3) < 1e-12
    assert abs(np.tan(theta_min()) - 2) < 1e-12
    N, contact, zero_force = solve_contact(np.arctan(2), 1.6, 0.0)
    assert abs(N[0] + 3.125) < 1e-12
    assert not contact[0] and not zero_force[0]
