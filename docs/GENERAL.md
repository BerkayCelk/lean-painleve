# Phase 9 — mechanisms with one shape variable (conjecture, nothing proved in Lean yet)

## Setting

A planar mechanism touches the floor at one point `P`, which slides to the left (`F = μN`). Its shape is described by one
variable `φ`. Total mass `m`; the centre of mass has the position `(X(φ), Y(φ))` relative to `P`; the kinetic energy
relative to the centre of mass is `K(φ) φ'² / 2` with `K > 0`. No other forces than gravity act. Equations:

    m (u' + X' φ'' + X'' φ'²) = F
    m (v' + Y' φ'' + Y'' φ'²) = N - m g
    K φ'' + K' φ'² / 2 = -(X' F + Y' N)

The rigid body of the papers: `X = ℓ cos φ`, `Y = ℓ sin φ`, `K = m r²`.

While `P` stays on the floor, `p N + b = 0` with

    p = 1/m + Y'(Y' + μ X') / K,   b = -g + β φ'²,   β = -Y'' + K' Y' / (2K)

and `p = 0` iff `μ = μP(φ) = -(K + m Y'²) / (m X' Y')` (for `X' Y' < 0`).

## Conjecture

1. A slip motion can approach `p = 0` with `N → ∞` iff `μP(φ) = μ` for some `φ` with `β > 0` and
   `m X' Y'² μP'(φ) / K > 2 β` (borderline case `=` open). The critical coefficient `μC` is the infimum of `μP` over
   these `φ`.
2. **Gap:** at an interior minimum of `μP` the left side is `0 < 2β`. So `μC` is strictly larger than the
   smallest friction coefficient of the paradox, for every such mechanism.
3. Unlike for the rigid body, the singular state may be reached with a finite force below `μC` (Case III of Nordmark,
   Várkonyi & Champneys); the telescopic example below is one.

Check: for the rigid body the condition is `tan² φ < (1 + ℓ²/r²) / 3`, as in `Critical.lean`.

## Numerical evidence

`numerics/explore_mechanisms.py`, `m = g = 1`; the measured value comes from integrated orbits, not from the formula.

| Mechanism | `μC / μmin` | formula | measured |
|---|---|---|---|
| uniform rod | 1.1547 | 1.5396 | 1.5394 |
| telescopic | 1.1324 | 1.4067 | 1.4065 |
| folding | 1.1353 | 1.1053 | 1.1052 |

So the ratio `2/√3` belongs to rigid bodies and is not universal.

## What is known

- Champneys & Várkonyi (2016), Section 5.1, and Nordmark, Várkonyi & Champneys (2018): phase portraits near `p = b = 0` for
  systems with any number of degrees of freedom, with the coefficients `α₁, α₂, α₃` taken constant to leading order.
  The condition above is `α₁ < α₃ < 0` written out. The local classification is theirs.
- Kristiansen & Hogan (2018): formula for rigid bodies.
- Not found (search of 2026-12-24, limited): the explicit condition in terms of `X, Y, K`, and the gap statement. Still
  to be read: Or & Rimon (2012), Or (2014), and the work on the double pendulum and the P-R manipulator.

## Plan

1. Definitions (`Mechanism`, slip motion) — need Berkay's approval.
2. Force equation `d/dt N` for a general mechanism; condition 1, "only if".
3. The gap statement. 4. Existence of diverging motions. 5. A real mechanism as an example.
