"""Draw `figures/orbits.pdf`: sliding motions of the uniform rod on both sides of the critical value."""

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from motion import mu_crit, slide, threshold_angle
from run_explain import BLUE, ORANGE, save
from run_regions import INK, MUTED, set_style


def main():
    set_style()
    fig, axes = plt.subplots(1, 2, figsize=(9.2, 3.5), sharey=True, layout="constrained")
    for ax, mu, title in zip(axes, (1.45, 1.7), ("No motion reaches the threshold", "Some motions reach it")):
        end = threshold_angle(mu)
        start = np.arctan(1 / mu) + 0.02
        omega = np.linspace(0.1, 0.97, 12) / np.sqrt(np.sin(start))
        reached, path = slide(np.full_like(omega, start), omega, mu, stop=1e-10, path=True)
        assert reached.any() == (mu > mu_crit())
        for i, hit in enumerate(reached):
            ax.plot(np.degrees(path[:, 0, i]), path[:, 1, i], color=ORANGE if hit else BLUE, lw=1.4)
        theta = np.linspace(start, end, 200)
        ax.plot(np.degrees(theta), 1 / np.sqrt(np.sin(theta)), color=INK, lw=1.4, ls="--")
        ax.axvline(np.degrees(end), color=INK, lw=1.4)
        ax.plot(np.degrees(end), 1 / np.sqrt(np.sin(end)), "o", ms=7, color=INK, mec="white", mew=1.5, zorder=5,
                clip_on=False)
        ax.set_xlim(np.degrees(start), np.degrees(end) + 0.03 * np.degrees(end - start))
        ax.set_ylim(0, 1.45)
        ax.set_xlabel("angle θ (degrees)")
        ax.set_title(f"{title}\n", loc="left", fontsize=10, color=INK, fontweight="bold")
        ax.text(0, 1.03, f"μ = {mu}", transform=ax.transAxes, color=MUTED, fontsize=8.5)
        ax.tick_params(length=3)
    axes[0].set_ylabel("angular velocity ω √(ℓ/g)")
    axes[0].text(0.03, 0.93, "above the dashed curve the force would pull", transform=axes[0].transAxes, color=INK,
                 fontsize=8)
    save(fig, "orbits")


if __name__ == "__main__":
    main()
