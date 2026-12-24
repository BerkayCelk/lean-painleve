"""Draw `figures/arm.pdf`: where the paradox of the two-rod arm begins, and motions close to a jam state."""

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap
from scipy.integrate import solve_ivp

from arm import G, M1, M2, MU0, TH0, coefficients, critical, jam_state
from run_explain import BLUE, ORANGE, save
from run_regions import INK, MUTED, set_style

LEVELS = [0.5, 0.6, 0.8, 1.0, 1.5, 2.5, 5]
LABEL_ROW = {0.6: 76, 0.8: 40, 1.0: 20, 1.5: 20, 2.5: 20, 5: 20}  # angle of the upper rod at which a line is labelled
WEIGHT = (M1 + M2) * G
COEFF = 1e-3  # value of slipCoeff at the start, relative to its value 1 / mass far away
STOP = 1e-9


def threshold_force(mu, phi, w, r1, r3):
    """Normal force that separates growth from decay close to the jam state."""
    free, d = coefficients(mu, *phi, *w)[3][2:], 1e-6
    ahead = coefficients(mu, *(phi + d * w), *(w + d * free))[1]
    behind = coefficients(mu, *(phi - d * w), *(w - d * free))[1]
    return (ahead - behind) / (2 * d) / (r3 - r1)


def motion(mu, phi, w, r1, force):
    """Slip motion that starts next to the state (phi, w) with the given normal force."""
    phi = phi + COEFF / (M1 + M2) / r1 * w
    coeff, load, *_ = coefficients(mu, *phi, *w)
    w = w * np.sqrt((G - coeff * force) / (load + G))

    def rhs(_, y):  # regular time: dt = coeff dtau
        coeff, load, response, free = coefficients(mu, *y)
        return np.concatenate([coeff * y[2:], coeff * free[2:] - load * response[2:]])

    def lift(_, y):
        return coefficients(mu, *y)[1]

    def close(_, y):
        return coefficients(mu, *y)[0] - STOP

    lift.terminal = close.terminal = True
    sol = solve_ivp(rhs, (0, 1e5), np.concatenate([phi, w]), method="LSODA", rtol=1e-10, atol=1e-14,
                    events=(lift, close), max_step=20)
    data = np.array([coefficients(mu, *y)[:2] for y in sol.y.T])
    return data[:, 0], -data[:, 1] / data[:, 0]


def main():
    set_style()
    fig, (left, right) = plt.subplots(1, 2, figsize=(9.2, 3.8), layout="constrained")
    angle = np.radians(np.linspace(0, 180, 181))
    values = np.array([[critical(a, b) for a in angle] for b in angle])
    shades = LinearSegmentedColormap.from_list("blue", ["#1b5fae", "#eaf2fc"])
    colors = [shades(v) for v in np.linspace(0, 1, len(LEVELS) - 1)]
    deg = np.degrees(angle)
    left.contourf(deg, deg, values, levels=LEVELS, colors=colors)
    lines = left.contour(deg, deg, values, levels=LEVELS[1:], colors="white", linewidths=1)
    spots = [(np.argmax(values[row] < level), row) for level, row in LABEL_ROW.items()]
    for text in left.clabel(lines, fmt="%g", fontsize=8, colors=INK, manual=spots, rightside_up=True):
        text.set_rotation(0)
    left.plot(np.degrees(TH0), np.degrees(TH0), "o", ms=8, color=ORANGE, mec="white", mew=1.5)
    left.annotate("straight arm, 8/15", np.degrees([TH0, TH0]), (97, 118), color=INK, fontsize=8.5,
                  fontweight="bold", arrowprops={"arrowstyle": "-", "color": INK, "lw": 0.8})
    left.set(xlabel="angle of the lower rod (degrees)", ylabel="angle of the upper rod (degrees)", xlim=(0, 135),
             xticks=range(0, 136, 45), yticks=range(0, 181, 45))
    left.set_title("Friction coefficient at which the paradox begins", loc="left", fontsize=10, color=INK,
                   fontweight="bold")

    mu = 1.02 * MU0
    phi, w, r1, r3 = jam_state(mu, ratio=2)
    limit = threshold_force(mu, phi, w, r1, r3)
    print(f"mu = {mu:.4f}, angles {np.degrees(phi).round(2)}, velocities {w.round(4)}, rates {r1:.4f} {r3:.4f}, "
          f"threshold force / weight {limit / WEIGHT:.4f}")
    for factor in (0.6, 0.8, 0.9, 0.97, 1.03, 1.1, 1.2, 1.4):
        coeff, force = motion(mu, phi, w, r1, factor * limit)
        grows = force[-1] > force[0]
        print(f"start {factor:.2f} x threshold: force / weight {force[0] / WEIGHT:.3f} -> {force[-1] / WEIGHT:.3g}, "
              f"last coefficient {coeff[-1] * WEIGHT:.1e}")
        assert grows == (factor > 1)
        right.plot(coeff * WEIGHT, force / WEIGHT, color=ORANGE if grows else BLUE, lw=1.6)
    right.axhline(limit / WEIGHT, color=INK, lw=1, ls="--")
    right.set(xscale="log", xlim=(COEFF, 1e-7), ylim=(0, 6 * limit / WEIGHT),
              xlabel="coefficient m p (the singular state is on the right)", ylabel="normal force N / (m g)")
    right.set_title("Motions close to a jam state, μ = 1.02 · 8/15", loc="left", fontsize=10, color=INK,
                    fontweight="bold")
    save(fig, "arm")


if __name__ == "__main__":
    main()
