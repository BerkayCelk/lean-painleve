"""Draw `figures/modes.{pdf,png}`: how the rod continues from a state with its end on the floor."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import ListedColormap

from contact_modes import MODES, admissible
from painleve import ROD
from run_regions import INK, centres, label, set_style, wash

MU = 1.6
OMEGA_MAX = 2.5
# jump, then `MODES`; the colours of `figures/regions.pdf` keep their meaning
COLORS = ListedColormap([wash("#f47230"), wash("#257de0"), wash("#8a5cc7"), wash("#999999", 0.12), wash("#00b894")])


def continuation(theta, omega, u):
    """0 where only a jump helps, else 1 + index of the first admissible mode."""
    ok = np.array([admissible(theta, omega, u, mode, MU, ROD) for mode in MODES])
    return np.where(ok.any(0), 1 + ok.argmax(0), 0)


def main():
    set_style()
    fig, axes = plt.subplots(1, 2, figsize=(9.2, 4.1), layout="constrained", sharey=True)
    deg, omega = centres(0, 90), centres(0, OMEGA_MAX)
    grid = np.radians(deg)[None, :], omega[:, None]
    line = np.linspace(0.5, 89.5, 1000)
    for ax, u, title in zip(axes, (-1.0, 0.0), ("The end slides to the left", "The end is at rest")):
        ax.imshow(continuation(*grid, u), origin="lower", extent=(0, 90, 0, OMEGA_MAX), aspect="auto",
                  cmap=COLORS, vmin=0, vmax=4, interpolation="nearest")
        ax.plot(line, 1 / np.sqrt(np.sin(np.radians(line))), color=INK, lw=1.5)
        ax.set_ylim(0, OMEGA_MAX)
        ax.set_xlabel("angle θ between rod and floor (degrees)")
        ax.set_xticks(range(0, 91, 15))
        ax.tick_params(length=3)
        ax.set_title(f"{title}, μ = {MU}", loc="left", fontsize=10, color=INK)
    roots = np.degrees(np.arctan(np.roots([1, -3 * MU, 4])))
    axes[0].vlines(roots, 0, 1 / np.sqrt(np.sin(np.radians(roots))), color=INK, lw=1.5)
    label(axes[0], 23, 0.65, "Sliding", "left, F = μN")
    label(axes[0], roots.mean(), 0.55, "Jump", "the end stops\nat once")
    label(axes[0], 45, 1.9, "Lift-off", "no contact force")
    label(axes[1], 55, 0.45, "Sticking", "|F| ≤ μN")
    label(axes[1], 22, 1.12, "Sliding", "right, F = −μN")
    label(axes[1], 45, 1.9, "Lift-off", "no contact force")
    axes[0].set_ylabel("angular velocity |ω| √(ℓ/g)")
    out = Path(__file__).resolve().parents[1] / "figures"
    fig.savefig(out / "modes.pdf", metadata={"CreationDate": None})
    fig.savefig(out / "modes.png", dpi=200)


if __name__ == "__main__":
    main()
