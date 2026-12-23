"""Draw `figures/regions.{pdf,png}`: consistency of the sliding rod in parameter space.

The colours come from the numerical solver, the boundary curves from the formulas proved in Lean.
"""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import ListedColormap, to_rgb

from painleve import mu_p, solve_contact

INK, MUTED, AXIS = "#191919", "#666666", "#c8c8c8"
MU_SECTION = 1.6
N_GRID = 500


def wash(color, alpha=0.3):
    return tuple(alpha * v + 1 - alpha for v in to_rgb(color))


# unique contact, none, unique lift-off, two solutions
COLORS = ListedColormap([wash("#999999", 0.12), wash("#f47230"), wash("#257de0"), wash("#00b894")])


def region(theta, mu, omega):
    _, contact, zero_force = solve_contact(theta, mu, omega)
    return np.select([contact & ~zero_force, ~contact & ~zero_force, ~contact & zero_force], [0, 1, 2], 3)


def centres(lo, hi):
    edges = np.linspace(lo, hi, N_GRID + 1)
    return (edges[1:] + edges[:-1]) / 2


def paint(ax, x, y, regions, extent):
    ax.imshow(regions, origin="lower", extent=extent, aspect="auto", cmap=COLORS, vmin=0, vmax=3,
              interpolation="nearest")
    ax.set_xlim(extent[:2])
    ax.set_ylim(extent[2:])


def label(ax, x, y, title, detail):
    ax.text(x, y, title, ha="center", va="bottom", color=INK, fontsize=9, fontweight="bold")
    ax.text(x, y, detail, ha="center", va="top", color=MUTED, fontsize=8, linespacing=1.3)


def set_style():
    plt.rcParams.update({"font.family": "sans-serif", "font.size": 9, "axes.edgecolor": AXIS,
                         "axes.labelcolor": INK, "xtick.color": MUTED, "ytick.color": MUTED,
                         "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42})


def main():
    set_style()
    fig, (left, right) = plt.subplots(1, 2, figsize=(9.2, 4.1), layout="constrained")
    deg = centres(0, 90)
    line_deg = np.linspace(0.5, 89.5, 1000)
    line = np.radians(line_deg)

    mu = centres(0, 4)
    paint(left, deg, mu, region(np.radians(deg)[None, :], mu[:, None], 0.0), (0, 90, 0, 4))
    left.plot(line_deg, mu_p(line), color=INK, lw=1.5)
    best = np.degrees(np.arctan(2))
    left.plot(best, 4 / 3, "o", ms=8, color=INK, mec="white", mew=1.5)
    left.annotate("minimum 4/3 at tan θ = 2", (best, 4 / 3), (0, -10), textcoords="offset points",
                  ha="center", va="top", color=INK, fontsize=8)
    left.annotate("$μ_P(θ)$", (np.degrees(np.arctan(0.5)), mu_p(np.arctan(0.5))), (-8, -4),
                  textcoords="offset points", ha="right", va="top", color=INK, fontsize=10)
    label(left, 58, 2.85, "No solution", "Painlevé paradox")
    label(left, 25, 0.75, "One solution", "contact maintained")
    left.set_ylabel("friction coefficient μ")
    left.set_title("Non-rotating rod (ω = 0)", loc="left", fontsize=10, color=INK)

    omega = centres(0, 2.5)
    paint(right, deg, omega, region(np.radians(deg)[None, :], MU_SECTION, omega[:, None]), (0, 90, 0, 2.5))
    right.plot(line_deg, 1 / np.sqrt(np.sin(line)), color=INK, lw=1.5)
    # μP θ = μ is the quadratic t² - 3 μ t + 4 = 0 in t = tan θ
    roots = np.degrees(np.arctan(np.roots([1, -3 * MU_SECTION, 4])))
    for r in roots:
        right.axvline(r, color=INK, lw=1.5)
    mid = roots.mean()
    label(right, 23, 0.65, "One solution", "contact maintained")
    label(right, mid, 0.55, "No solution", "Painlevé\nparadox")
    label(right, 28, 2.05, "One solution", "lift-off")
    label(right, mid, 1.9, "Two solutions", "contact\nor lift-off")
    right.set_ylabel("angular velocity ω √(ℓ/g)")
    right.set_title(f"Rotating rod, μ = {MU_SECTION}", loc="left", fontsize=10, color=INK)

    for ax in (left, right):
        ax.set_xlabel("angle θ between rod and floor (degrees)")
        ax.set_xticks(range(0, 91, 15))
        ax.tick_params(length=3)
    out = Path(__file__).resolve().parents[1] / "figures"
    out.mkdir(exist_ok=True)
    fig.savefig(out / "regions.pdf", metadata={"CreationDate": None})
    fig.savefig(out / "regions.png", dpi=200)


if __name__ == "__main__":
    main()
