# Derivation (draft — definitions and hypotheses are owned by the human)

Status: DRAFT to be checked sign by sign before any Lean statement is frozen.

## Setup

- Floor horizontal: `x` along the floor, `y` up.
- Uniform rod: length `2ℓ`, mass `m > 0`, angle `θ` measured from the floor (`0 < θ < π/2`).
- Contact at the lower end `P = (x, 0)`; centre of mass
  `CM = (x + ℓ cos θ, ℓ sin θ)`.
- Inertia about the centre of mass: `I = m ℓ² / 3`.
- Contact force: normal `N ≥ 0` (up), friction `F` along `x`.
- Sliding convention: the lower end slides **left** (`ẋ < 0`), so friction on the rod is to the
  right and Coulomb gives `F = +μ N`, `μ ≥ 0`.

## Equations (Newton–Euler)

Unknowns at the instant: `a = ẍ`, `α = θ̈`, `N`, `F` (parameters: `θ`, `θ̇`, `m`, `ℓ`, `g`, `μ`).

1. `m (a − ℓ cos θ · θ̇² − ℓ sin θ · α) = F`
2. `m (ℓ cos θ · α − ℓ sin θ · θ̇²) = N − m g`
3. `(m ℓ² / 3) α = ℓ (F sin θ − N cos θ)`

Constraint: the contact end stays on the floor (`y_P = 0`) — already used in the kinematics above.

## Elimination (sign check needed)

From (3) with `F = μ N`:

`α = 3 N (μ sin θ − cos θ) / (m ℓ)`

Substitute into (2):

`N · (1 + 3 cos²θ − 3 μ sin θ cos θ) = m (g − ℓ sin θ · θ̇²)`

So with `B(μ, θ) = 1 + 3 cos²θ − 3 μ sin θ cos θ`:

- `B < 0` ⟺ `μ > (1 + 3 cos²θ) / (3 sin θ cos θ) =: μ_P(θ)`
- at rest (`θ̇ = 0`): `N = m g / B`, so `B < 0` forces `N < 0`, contradicting `N ≥ 0`.

Closed form: `μ_P(θ) = (tan²θ + 4) / (3 tan θ)`; minimum `4/3` at `tan θ = 2`
(since `t² + 4 − 4t = (t − 2)²`).

Numeric check (literature, θ = 63°, μ = 1.6): `B = −0.324`, `N = −3.1 mg`.
