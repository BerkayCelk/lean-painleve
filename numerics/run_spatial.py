"""Draw `figures/spatial.pdf`: singular states of a cube and a brick, and motions of the cube into the paradox.

Also prints the table of the fifth paper.
"""

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import ListedColormap

from rigid_body import accelerations, brick, coeff_load, cone, force, frame, mu_min, response, turn_rate
from run_explain import BLUE, ORANGE, save
from run_regions import INK, MUTED, set_style

FACTOR = 1.15  # friction coefficient of the maps, relative to mu_min
MU = 1.1  # friction coefficient of the motions of the cube
ANGLES = (90, 60, 40, 25)  # sliding direction at the start, measured from the direction in which `p` is smallest
STOP = 1e-7
TILT = 45  # largest tilt in the maps (degrees)


def disk_map(body, size):
    """Number of attracting directions on the disk of orientations; -1 without singular directions."""
    S, mu, d = response(body), FACTOR * mu_min(body), body[2] / np.linalg.norm(body[2])
    e1 = np.cross([0, 0, 1.0], d) if abs(d[2]) < 0.99 else np.array([1.0, 0, 0])
    e1 /= np.linalg.norm(e1)
    x, y = np.meshgrid(*[np.linspace(-TILT, TILT, size)] * 2)
    tilt = np.maximum(np.hypot(x, y), 1e-9)
    side = (x[..., None] * e1 + y[..., None] * np.cross(d, e1)) / tilt[..., None]
    n = np.cos(np.radians(tilt))[..., None] * d + np.sin(np.radians(tilt))[..., None] * side
    a = np.sum(n * (n @ S), axis=-1)
    c = n @ S - a[..., None] * n
    k = np.linalg.norm(c, axis=-1)
    q = a / (mu * k)
    u, beta = c / k[..., None], np.sqrt(np.maximum(1 - q * q, 0))
    count = np.zeros_like(a)
    for s in (1, -1):
        v = q[..., None] * u + s * beta[..., None] * np.cross(n, u)
        w = np.cross(n, v)
        count += np.sum(w * (n @ S), axis=-1) * np.sum(w * ((n - mu * v) @ S), axis=-1) > 0
    return np.where(tilt >= TILT, np.nan, np.where(q >= 1, -1, count))


def motion(body, mu, n, v):
    """Slip motion with zero angular velocity at the start: times, forces, sliding angles, and `T`."""

    def rhs(x):  # regular time: dt = p dtau
        n, w, v = x[:3], x[3:6], x[6:9]
        p, b = coeff_load(body, mu, n, w, v)
        al, A = accelerations(body, n, w, np.zeros(3))
        al1, A1 = accelerations(body, n, w, force(mu, n, v))
        return np.concatenate([p * np.cross(n, w), p * al - b * (al1 - al),
                               p * (A + np.cross(v, w)) - b * (A1 - A), [p]]), p, b

    x, rows, h = np.concatenate([n, np.zeros(3), v, [0.0]]), [], 2e-3
    while True:
        k1, p, b = rhs(x)
        _, _, u, _ = frame(body, x[:3])
        cos = u @ x[6:9] / np.linalg.norm(x[6:9])
        rows.append((x[9], -b / p, np.degrees(np.arccos(np.clip(cos, -1, 1)))))
        if p < STOP or len(rows) > 40000:
            break
        rate = max(abs(k1[6:9]).max() / np.linalg.norm(x[6:9]), abs(b) * abs(turn_rate(body, mu, x[:3], x[6:9])) / p)
        step = h / rate * 5
        k2 = rhs(x + step / 2 * k1)[0]
        k3 = rhs(x + step / 2 * k2)[0]
        x = x + step / 6 * (k1 + 2 * k2 + 2 * k3 + rhs(x + step * k3)[0])
    t, N, angle = np.array(rows).T
    c = np.sqrt(-b / (2 * turn_rate(body, mu, x[:3], x[6:9])))
    assert p < STOP and np.all(N > 0)
    return t, N, angle, t[-1] + (c / N[-1]) ** 2, c


def main():
    print("body, lambda2/lambda1, lambda3/lambda1, mu_min")
    for name, body in [("rod", (1.0, np.diag([1 / 3, 1 / 3, 1e-9]), np.array([0, 0, 1.0]))),
                       ("cube on a corner", brick(1, 1, 1)), ("brick 1:2:3 on a corner", brick(1, 2, 3)),
                       ("brick 1:1:4 on a corner", brick(1, 1, 4)), ("cone, radius = height / 2", cone(0.5)),
                       ("thin cone", cone(1e-6))]:
        lam = np.linalg.eigvalsh(response(body))
        print(f"{name:28s} {lam[1] / lam[0]:.3f} {lam[2] / lam[0]:.3f} {mu_min(body):.4f}")

    set_style()
    fig = plt.figure(figsize=(9.2, 6.6), layout="constrained")
    top, bottom = fig.subfigures(2, 1, height_ratios=[1.1, 1])
    axes = top.subplots(1, 2)
    colors = ListedColormap(["#eef0f3", ORANGE, "#9cc3ee", BLUE])
    for ax, body, title in zip(axes, (brick(1, 1, 1), brick(1, 2, 3)), ("Cube on a corner", "Brick 1 : 2 : 3 on a corner"),
                               strict=True):
        values = disk_map(body, 1001)
        kinds = sorted(set(values[np.isfinite(values)].astype(int)))
        print(title, "share of the disk:", {i: round(float(np.mean(values[np.isfinite(values)] == i)), 4) for i in kinds})
        ax.imshow(values, origin="lower", extent=(-TILT, TILT, -TILT, TILT), cmap=colors, vmin=-1.5, vmax=2.5,
                  interpolation="nearest")
        ax.add_patch(plt.Circle((0, 0), TILT, fill=False, color=MUTED, lw=1))
        ax.plot(0, 0, "+", color=INK, ms=7)
        ax.set(xlim=(-47, 47), ylim=(-47, 47), aspect="equal", xticks=range(-45, 46, 15), yticks=range(-45, 46, 15),
               xlabel="tilt (degrees)")
        ax.grid(False)
        for s in ax.spines.values():
            s.set_visible(False)
        ax.set_title(title, loc="left", fontsize=10, color=INK, fontweight="bold")
    handles = [plt.Line2D([], [], marker="s", ls="", ms=9, color=colors(i)) for i in (3, 2, 1, 0)]
    top.legend(handles, ["both singular directions attract", "one attracts, one repels", "both repel", "no paradox"], loc="outside lower center",
               ncols=4, frameon=False, fontsize=9)

    left, right = bottom.subplots(1, 2)
    body = brick(1, 1, 1)
    ev, V = np.linalg.eigh(response(body))
    d = V[:, 0] * np.sign(V[:, 0] @ body[2])
    n = (np.sqrt(ev[2]) * d + np.sqrt(ev[0]) * V[:, 2]) / np.sqrt(ev[0] + ev[2])
    a, k, u, e = frame(body, n)
    final = np.degrees(np.arccos(a / (MU * k)))
    print(f"singular angle {final:.2f}")
    shades = ["#1b5fae", BLUE, "#6ba6e6", "#a9cbef"]
    for angle, color in zip(ANGLES, shades, strict=True):
        r = np.radians(angle)
        t, N, beta, T, c = motion(body, MU, n, 0.5 * (np.cos(r) * u + np.sin(r) * e))
        assert np.all(np.diff(N) > 0) or angle >= 60
        rest = T - t
        i = np.searchsorted(-rest, -1e-6)
        print(f"start {angle}: T = {T:.5f}, end angle {beta[-1]:.2f}, N sqrt(T-t) / limit "
              f"{N[i] * np.sqrt(rest[i]) / c:.4f}, steps {len(t)}")
        left.plot(1e3 * t, beta, color=color, lw=2)
        left.annotate(f"{angle}°", (0, angle), xytext=(-4, 0), textcoords="offset points", ha="right", va="center",
                      fontsize=8.5, color=INK)
        left.plot(1e3 * t[-1], beta[-1], "o", ms=5, color=color, mec="white", mew=1, zorder=5)
        right.loglog(rest, N / 9.81, color=color, lw=2)
    x = np.array([1e-9, 1e-4])
    right.loglog(x, 1.7 * c / 9.81 / np.sqrt(x), "--", color=MUTED, lw=1.2)
    right.annotate("slope −1/2", (1e-6, 1.7 * c / 9.81 / np.sqrt(1e-6)), xytext=(-26, 12), textcoords="offset points", fontsize=9,
                   color=INK, ha="center")
    right.set(xlabel=r"time before the end, $T-t$ (s)", ylabel="normal force / weight", xlim=(1e-9, 0.1))
    right.invert_xaxis()
    left.set(xlabel="time (ms)", ylabel="sliding direction (degrees)", ylim=(0, 95), yticks=(0, 30, 60, 90))
    left.margins(x=0.09)
    left.set_title("The force turns the sliding direction …", loc="left", fontsize=10, color=INK, fontweight="bold")
    right.set_title("… until it diverges", loc="left", fontsize=10, color=INK, fontweight="bold")
    save(fig, "spatial")


if __name__ == "__main__":
    main()
