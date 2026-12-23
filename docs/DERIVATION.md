# Derivation (definitions and hypotheses are owned by the human)

Status: signed off by Berkay on 2026-12-23, with the complementarity form of unilateral contact.
Lean counterpart: `LeanPainleve/Defs.lean`.

## Setup

- Floor horizontal: `x` along the floor, `y` up.
- Rigid body of mass `m > 0` touching the floor at `P = (x, 0)`, a fixed point of the body (a tip). The centre of mass has distance
  `ℓ > 0` from `P`; the line from `P` to it makes the angle `θ` with the floor (`0 < θ < π/2`):
  `CM = (x + ℓ cos θ, ℓ sin θ)`.
- Inertia about the centre of mass: `I = m r²`, with radius of gyration `r > 0`.
- Uniform rod of length `2ℓ`: `r² = ℓ² / 3`.
- Contact force: normal `N ≥ 0` (up), friction `F` along `x`.
- Sliding convention: the contact point slides **left** (`ẋ < 0`), so friction on the body is to the
  right and Coulomb gives `F = +μ N`, `μ ≥ 0`.

## Equations (Newton–Euler)

Unknowns at the instant: `a = ẍ_P`, `aₙ = ÿ_P`, `α = θ̈`, `N`, `F` (parameters: `θ`, `θ̇`, `m`, `r`, `ℓ`, `g`, `μ`).

1. `m (a − ℓ cos θ · θ̇² − ℓ sin θ · α) = F`
2. `m (aₙ + ℓ cos θ · α − ℓ sin θ · θ̇²) = N − m g`
3. `m r² α = ℓ (F sin θ − N cos θ)`

Unilateral contact (at the instant `y_P = 0`, `ẏ_P = 0`): `N ≥ 0`, `aₙ ≥ 0`, `N · aₙ = 0`. Either the
contact is maintained (`aₙ = 0`) or the contact force vanishes (`N = 0`).

## Elimination

From (3) with `F = μ N`:

`α = ℓ N (μ sin θ − cos θ) / (m r²)`

Substitute into (2):

`m aₙ = N · (1 + (ℓ²/r²) cos θ (cos θ − μ sin θ)) − m (g − ℓ sin θ · θ̇²)`

So with `B(μ, θ) = 1 + (ℓ²/r²) cos θ (cos θ − μ sin θ)`:

- `B < 0` ⟺ `μ > (r² + ℓ² cos²θ) / (ℓ² sin θ cos θ) =: μ_P(θ)`
- if `ℓ sin θ · θ̇² < g` and `B ≤ 0`, then `N ≥ 0` gives `aₙ < 0`: no consistent solution, neither
  with maintained contact nor with lift-off.
- if `ℓ sin θ · θ̇² < g` and `B > 0`: solution with `aₙ = 0`, `N = m (g − ℓ sin θ · θ̇²) / B`.
- if `ℓ sin θ · θ̇² ≥ g`: `N = 0` is always consistent (lift-off if the inequality is strict).
- non-rotating body (`θ̇ = 0`, the contact point still slides), maintained contact: `N = m g / B`.

Closed form with `t = tan θ` and `q = √(r² + ℓ²)`: `μ_P(θ) = (r² t² + q²) / (ℓ² t)`; minimum
`2 r q / ℓ²` at `t = q / r` (since `r² t² + q² − 2 r q t = (r t − q)²`).

Uniform rod: `B = 1 + 3 cos²θ − 3 μ sin θ cos θ`, `μ_P(θ) = (1/3 + cos²θ) / (sin θ cos θ)`, minimum
`4/3` at `tan θ = 2`.

Numeric check, uniform rod, μ = 1.6, maintained contact: `tan θ = 2` gives `B = −0.32`, `N = −3.125 mg`;
θ = 63° gives `B = −0.3233`, `N = −3.093 mg` (literature: `−3.1 mg`).
