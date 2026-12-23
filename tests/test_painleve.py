"""Compare the raw numerical solution with the statements proved in Lean."""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "numerics"))
from painleve import contact_force, mu_p, solve_contact

RNG = np.random.default_rng(0)
SIZE = 200_000
THETA = RNG.uniform(0.01, np.pi / 2 - 0.01, SIZE)
# Half of the samples lie within 20 % of the threshold.
MU = np.where(RNG.random(SIZE) < 0.5, RNG.uniform(0, 5, SIZE), mu_p(THETA) * RNG.uniform(0.8, 1.2, SIZE))
OMEGA = RNG.uniform(-3, 3, SIZE)
BODY = dict(m=0.7, l=1.3, g=9.81)
# Rotation rates scaled so that slow and fast rotation both occur.
OMEGA = OMEGA * np.sqrt(BODY["g"] / BODY["l"])


def test_classification():
    _, contact, zero_force = solve_contact(THETA, MU, OMEGA, **BODY)
    fast = BODY["l"] * np.sin(THETA) * OMEGA**2 > BODY["g"]
    above = MU > mu_p(THETA)
    for f in (False, True):
        for a in (False, True):
            assert np.count_nonzero((fast == f) & (above == a)) > 1000
    # unique contact, none, unique lift-off, two solutions
    np.testing.assert_array_equal(contact, fast == above)
    np.testing.assert_array_equal(zero_force, fast)


def test_contact_force():
    N, _, _ = solve_contact(THETA, MU, OMEGA, **BODY)
    np.testing.assert_allclose(N, contact_force(THETA, MU, OMEGA, **BODY), rtol=1e-6)


def test_threshold_minimum():
    theta = np.linspace(0.01, np.pi / 2 - 0.01, 200_001)
    values = mu_p(theta)
    assert values.min() >= 4 / 3 - 1e-12
    assert abs(values.min() - 4 / 3) < 1e-8
    assert abs(np.tan(theta[values.argmin()]) - 2) < 1e-3


def test_literature_value():
    N, contact, zero_force = solve_contact(np.arctan(2), 1.6, 0.0)
    assert abs(N[0] + 3.125) < 1e-12
    assert not contact[0] and not zero_force[0]
