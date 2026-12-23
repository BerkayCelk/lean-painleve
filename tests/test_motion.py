"""Compare numerical sliding motions with the critical coefficient proved in Lean."""

import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "numerics"))
from motion import initial_states, mu_crit, slide, threshold_angle
from painleve import ROD, mu_p

RADII = [0.2, ROD, 1.5]


def test_critical_value_of_the_rod():
    assert mu_crit() == pytest.approx(8 / (3 * np.sqrt(3)), rel=1e-14)


@pytest.mark.parametrize("r", RADII)
def test_threshold_angle(r):
    mu = 1.1 * mu_crit(r)
    assert mu_p(threshold_angle(mu, r), r) == pytest.approx(mu, rel=1e-10)


@pytest.mark.parametrize("r", RADII)
@pytest.mark.parametrize("factor", [0.9, 0.95])
def test_below_the_critical_value_every_motion_loses_its_force(r, factor):
    mu = factor * mu_crit(r)
    # Close to the critical value the force vanishes only very near the threshold: with a stopping
    # distance of 1e-6 some of these motions would be counted as reaching it.
    assert not slide(*initial_states(mu, 300, r), mu, r, stop=1e-10).any()


@pytest.mark.parametrize("r", RADII)
@pytest.mark.parametrize("factor", [1.1, 1.3])
def test_above_the_critical_value_some_motions_reach_the_threshold(r, factor):
    mu = factor * mu_crit(r)
    assert slide(*initial_states(mu, 300, r), mu, r, stop=1e-10).any()


@pytest.mark.parametrize("r", RADII)
def test_force_grows_on_the_way_to_the_threshold(r):
    mu = 1.2 * mu_crit(r)
    reached, path = slide(*initial_states(mu, 300, r), mu, r, path=True)
    final = np.nanmax(path[:, 2, reached], axis=0)
    # Forces grow like a power of the distance; the exceptional motion with finite force has measure zero.
    assert np.median(final) > 20
