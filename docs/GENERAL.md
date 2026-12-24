# Phase 9 — general mechanisms (conjectures, nothing proved in Lean yet)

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

## Several shape variables

`X, Y` are now functions of `φ ∈ ℝⁿ` and `K(φ)` is a positive definite matrix. With `G = K⁻¹(∇Y + μ ∇X)`:
`p = 1/m + ∇Y · G`, `b = -g + B(φ', φ')` (quadratic), and along a slip motion

    p' = α₁ = ∇p · φ',   b' = α₂ - α₃ N,   α₃ = 2 B(φ', G) =: c · φ'.

A motion can approach `p = b = 0` with `N → ∞` if `α₁ < α₃ < 0` there and `N` is above the threshold `α₂ / (α₃ - α₁)`.

4. **Loss of the gap.** Let `φ₀` be an interior minimum of `μP`, so that `∇p = 0` there. For `n = 1` this forces a gap (2.).
   For `n ≥ 2` there is a direction `w ⊥ c`. If `B(w, w) > 0` for one, then jamming is possible for every `μ > μmin` close to
   `μmin`: `μC = μmin`. If `B ≤ 0` on `c^⊥`, then a gap remains near `φ₀`.

Evidence (`numerics/explore_links.py`, integrated motions):

| Mechanism | `B` on `c^⊥` | Result |
|---|---|---|
| two-link arm sliding on its tip | `> 0` | jams at `1.002 μmin`; the threshold force separates the orbits as predicted |
| compass biped, three sets of masses | `< 0` (first two checked) | no jamming state below about `1.10` to `1.12 μmin` |

The biped model was checked by a hand calculation (stance leg horizontal, point masses). The numerator `N_B` printed in the
appendix of Or (2014) disagrees with it, the denominator agrees; the printed formula seems to contain an error. We
could not compare with the value `μmin ≈ 0.5533` of that paper, because we did not find its parameter values in the text.

## What is known

- Champneys & Várkonyi (2016), Section 5.1, and Nordmark, Várkonyi & Champneys (2018): phase portraits near `p = b = 0` for
  systems with any number of degrees of freedom, with the coefficients `α₁, α₂, α₃` taken constant to leading order.
  The condition above is `α₁ < α₃ < 0` written out. The local classification is theirs.
- Kristiansen & Hogan (2018): formula for rigid bodies.
- Not found (search of 2026-12-24, limited): the explicit condition in terms of `X, Y, K`, and the gap statement. Still
  to be read: the double-pendulum paper (10.1115/1.4037033) and the P-R manipulator.
- Or & Rimon (2012), Proposition 4.3 and Theorem 1: `μC = (2/√3) μmin` for a pendulum on a slider (IPOS), by linearization.
- **Or (2014), Conclusion:** generalizing the explicit expressions of `μmin` and `μC` to `n` degrees of freedom "is currently
  an open problem"; the biped was studied only numerically. Still to be checked: whether a later paper solved it.

## Plan

1. Definitions (`Mechanism`, slip motion) — need Berkay's approval.
2. Force equation `d/dt N` for a general mechanism; condition 1, "only if".
3. The gap statement. 4. Existence of diverging motions.
5. Statement 4 for `n = 2` (loss of the gap), with the two-link arm as an example.
