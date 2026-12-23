"""Draw `figures/solutions.pdf` (why there are zero, one or two solutions) and `figures/minimum.pdf`
(the threshold for different bodies)."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from painleve import ROD, mu_min, mu_p, solve_contact, theta_min
from run_regions import INK, MUTED, set_style

BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
OUT = Path(__file__).resolve().parents[1] / "figures"


def save(fig, name):
    fig.savefig(OUT / f"{name}.pdf", metadata={"CreationDate": None})
    fig.savefig(OUT / f"{name}.png", dpi=200)


def solutions():
    """Normal acceleration of the contact point against the normal force, uniform rod, tan θ = 2."""
    theta = np.arctan(2)
    slow, fast = 0.0, np.sqrt(2 / np.sin(theta))
    panels = [("One solution", "no rotation, μ = 1", 1.0, slow), ("No solution", "no rotation, μ = 1.6", 1.6, slow),
              ("One solution", "fast rotation, μ = 1", 1.0, fast), ("Two solutions", "fast rotation, μ = 1.6", 1.6, fast)]
    fig, axes = plt.subplots(1, 4, figsize=(9.2, 2.75), sharey=True, layout="constrained")
    force = np.array([0.0, 4.3])
    for ax, (title, detail, mu, omega) in zip(axes, panels):
        N, contact, zero_force = solve_contact(theta, mu, omega)
        # The line through the two states computed by the solver: (N, 0) and (0, -D).
        free = np.sin(theta) * omega**2 - 1
        accel = free - free / N[0] * force
        ax.plot([0, 0, 4.3], [2.9, 0, 0], color=BLUE, lw=5, solid_capstyle="butt", solid_joinstyle="miter")
        ax.plot(force, accel, color=INK, lw=1.5)
        points = [(N[0], 0)] * bool(contact[0]) + [(0, free)] * bool(zero_force[0])
        for x, y in points:
            ax.plot(x, y, "o", ms=9, color=ORANGE, mec="white", mew=1.5, zorder=5, clip_on=False)
        ax.set_xlim(-0.35, 4.3)
        ax.set_ylim(-2.6, 2.9)
        ax.set_xticks(range(5))
        ax.set_yticks([-2, -1, 0, 1, 2])
        ax.tick_params(length=3)
        ax.set_title(f"{title}\n", loc="left", fontsize=10, color=INK, fontweight="bold")
        ax.text(0, 1.03, detail, transform=ax.transAxes, color=MUTED, fontsize=8.5)
        ax.set_xlabel("normal force N / mg")
    axes[0].set_ylabel("normal acceleration $a_n$ / g")
    axes[1].text(2.1, 0.2, "allowed by the floor", color=INK, fontsize=8, ha="center", va="bottom")
    axes[1].text(0.1, -2.05, "equations of\nmotion", color=INK, fontsize=8, ha="left", va="center")
    save(fig, "solutions")


def minimum():
    fig, (left, right) = plt.subplots(1, 2, figsize=(9.2, 3.3), layout="constrained")
    bodies = [(0.2, BLUE, "r = 0.2 ℓ", 58, 0.3), (ROD, ORANGE, "uniform rod", 61, 1.75), (1.0, AQUA, "r = ℓ", 48, 3.3)]
    theta = np.linspace(0.01, np.pi / 2 - 0.001, 4000)
    for r, color, name, x, y in bodies:
        left.plot(np.degrees(theta), mu_p(theta, r), color=color, lw=2)
        left.plot(np.degrees(theta_min(r)), mu_min(r), "o", ms=8, color=color, mec="white", mew=1.5, zorder=5)
        left.text(x, y, name, color=INK, fontsize=8.5, ha="center")
    left.set_xlim(0, 90)
    left.set_ylim(0, 5)
    left.set_xticks(range(0, 91, 15))
    left.set_xlabel("angle θ (degrees)")
    left.set_ylabel("critical friction coefficient $μ_P$")
    left.set_title("Threshold for three bodies", loc="left", fontsize=10, color=INK)

    ratio = np.linspace(0, 1.2, 400)
    right.plot(ratio, mu_min(ratio), color=INK, lw=2)
    for r, color, name, _, _ in bodies:
        right.plot(r, mu_min(r), "o", ms=8, color=color, mec="white", mew=1.5, zorder=5)
        text = f"{name}: 4/3" if r == ROD else f"{name}: {mu_min(r):.2f}"
        right.annotate(text, (r, mu_min(r)), (9, -3), textcoords="offset points", color=INK, fontsize=8.5, va="top")
    right.set_xlim(0, 1.2)
    right.set_ylim(0, 4)
    right.set_xlabel("radius of gyration r / ℓ")
    right.set_ylabel("smallest critical friction $μ_{min}$")
    right.set_title("Smallest friction coefficient for the paradox", loc="left", fontsize=10, color=INK)
    for ax in (left, right):
        ax.tick_params(length=3)
    save(fig, "minimum")


if __name__ == "__main__":
    set_style()
    solutions()
    minimum()
