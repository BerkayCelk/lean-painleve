# Phase 9 — general mechanisms

**Proved in Lean** (`LeanPainleve/Mechanism.lean`, any finite number of shape variables; `LeanPainleve/OneShape.lean`, one):

- `Mechanism.Dynamics.normal_accel_eq`: the force equation; `Mechanism.exists_slipContact_iff`: consistent slip exists iff
  `b ≥ 0` or `p > 0`.
- `Mechanism.eventually_not_jamState`: the gap (statement 2) near one configuration, with the extra hypothesis `β ≠ 0`.
- `Mechanism.exists_jamState_of_pos` (`LeanPainleve/GapLoss.lean`): loss of the gap (statement 4), any number of shape
  variables. Assumptions: `φ₀` is a local minimum with `p = 0`, the second derivative of `p` is positive in the direction
  `w₀`, `c · w₀ = 0`, `c ≠ 0`, `B(w₀, w₀) > 0`. Conclusion: jam states exist for `μ > μmin` arbitrarily close to `μmin`.
  Numerically the biped with the free leg hanging down fails only `B(w₀,w₀) > 0`; with the leg pointing up it satisfies all.
- `Mechanism.JamState.exists_slipMotion` (`LeanPainleve/SlipMotion.lean`): next to every jam state there is a slip motion
  in time whose normal force tends to infinity in finite time, for any number of shape variables. Extra smoothness:
  `X, Y ∈ C³`, `K ∈ C²`. The analysis is in `LeanPainleve/SingularFlow.lean` (new time `dt = p dτ`, in which the equation
  is regular, the states `p = b = 0` are equilibria and `N` grows at least linearly).
- `Mechanism.exists_diverging_slipMotion`: both combined, diverging motions for `μ > μmin` arbitrarily close to `μmin`.
- `LeanPainleve/TwoLinkArm.lean`, a concrete arm: two uniform hinged rods of length 2, lower mass 1, upper mass 4.
  `arm_consistent`: for `0 ≤ μ < 8/15` slip is consistent in every state. `arm_no_gap`: for `μ > 8/15` arbitrarily close to
  `8/15` there are motions with a diverging force, with the arm almost straight at the angle `arctan 4`. So this arm has no
  gap at all. `arm_energy` derives its inertia from the two rods; `tests/test_two_link_arm.py` checks the formulas and one
  diverging motion with an independently built model.
- `Mechanism.SlipMotion.exists_limit` (`LeanPainleve/LimitState.lean`): the converse, any number of shape variables, `μ ≥ 0`.
  If the force of a slip motion with bounded shape diverges in finite time, the state converges to one with `p = b = 0`
  and `α₃² ≤ α₁ α₃`, that is `α₁ ≤ α₃ ≤ 0` (a jam state up to equality) or `0 ≤ α₃ ≤ α₁`. The velocities are bounded
  because friction only removes energy; the integral of `N` is bounded by the vertical momentum.
- `Mechanism.exists_gap`: hence the gap for one shape variable (`β ≠ 0`) holds for motions, not only for jam states.
- `arm_not_diverging`: for `0 ≤ μ < 8/15` the force of the two-rod arm diverges in no slip motion with bounded angles. With
  `arm_no_gap`, the critical coefficient of this arm is exactly `8/15`.
- `LeanPainleve/CriticalShape.lean`, one shape variable (statement 1): with `jamRate = -m Y' ∂p/∂φ`,
  `exists_diverging_of_lt_jamRate`: `p = 0`, `β > 0`, `2β < jamRate` at a shape gives diverging motions close to it, for every
  `g > 0`; `SlipMotion.exists_le_jamRate`: a diverging motion with bounded shape converges to a shape with `p = 0`, `β > 0`,
  `2β ≤ jamRate`. `jamRate_critCoeff`: `jamRate = m X' Y'² μP' / K` (`critCoeff` is `μP`). `isGLB_diverging`: `μC` is the infimum
  of the friction coefficients with a diverging force, if strict inequality holds arbitrarily close to it. This is an
  infimum only: divergence for *every* `μ > μC` is not claimed. `exists_gap_of_isCompact`: the gap on a compact set of shapes.
  `rigidBody_jamRate_iff`: for the rigid body the inequality is `3 r² tan² θ < r² + l²`, as in `Critical.lean`.
  The helper definitions `jamRate` and `critCoeff` were approved on 2026-12-24.
- `rigidBody_slipContact_iff`: the definition contains the rigid body of the other papers.
- `LeanPainleve/CriticalGeneral.lean`, any number of shape variables. `exists_jamState_iff_direction`: a jam state exists at `φ`
  iff `p = 0` and some `w` has `B(w,w) > 0`, `α₁(w) < α₃(w) < 0` (independent of `g`). `exists_diverging_iff_jamState`: if at the
  shape of every state that satisfies the necessary condition some direction `e` has `α₁(e) < α₃(e) < 0`, the force diverges iff
  a jam state exists. `isGLB_diverging_of_isGLB_jamState`: `μC` is the infimum over jam states under the same condition below it.
  The condition holds if `∇p` and `B(·,G)` are linearly independent; it fails where `∇p = 0`.
- `arm_isLeast_inconsistent`, `arm_isGLB_diverging`, `arm_ratio`: `μmin = μC = 8/15` for the arm, so `2/√3` is not universal.
- `LeanPainleve/FiniteForce.lean`, `exists_finite_slipMotion` (statement 3): at a state with `p = b = 0`, `α₃ < α₁ < 0`, `α₂ < 0`
  let `N₀ = α₂ / (α₃ - α₁)`. All slip motions that start close to it with `p > 0` and `|N - N₀| < ε` reach `p = b = 0` in finite
  time with `|N - N₀| < ε`. `arm_finite_force`: the straight arm at `4/√3 < tan θ < 4`, `μ = (16 + tan² θ) / (15 tan θ)`.
- `LeanPainleve/FiniteOnly.lean`: `expMechanism` (new example, `Y = φ`, `K = exp φ`, `X' = -(1 + exp φ)(2 + exp φ)`): for every
  `0 < μ < 1/2` the paradox occurs, the force diverges in no motion with bounded shape, and singular states are reached with a
  bounded force. No other new definitions.

Berkay approved the definition `Mechanism` on 2026-12-24 (with `n` shape variables, no motors, no joint friction).
`JamState` (the local condition `p = b = 0`, `α₁ < α₃ < 0`) was approved on 2026-12-24 as well. The new definitions
`SlipMotion` and `ForceDiverges` (same form as for the rigid body) were approved on 2026-12-24.
Statements 1, 2, 3 (existence, with the examples above) and the first half of 4 below are now theorems; the case of equality in 1
and the last sentence of 4 are not proved. For the telescopic example statement 3 is numerical only.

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

## Statements

1. A slip motion can approach `p = 0` with `N → ∞` iff `μP(φ) = μ` for some `φ` with `β > 0` and
   `m X' Y'² μP'(φ) / K > 2 β` (borderline case `=` open). The critical coefficient `μC` is the infimum of `μP` over
   these `φ`.
2. **Gap:** at an interior minimum of `μP` the left side is `0 < 2β`. So `μC` is strictly larger than the
   smallest friction coefficient of the paradox, provided `β ≠ 0` at the minimum.
   *Corrected on 2026-12-24:* the first version claimed this for every mechanism. With `m = K = g = 1`, `Y' = 1 + φ²/2`,
   `X' = -(1 + Y'²) / (Y' (1 + φ²))` one has `μP = 1 + φ²` and `β = -φ`, and integrated motions diverge at `1.0001 μmin`.
3. Unlike for the rigid body, the singular state may be reached with a finite force below `μC` (Case III of Nordmark,
   Várkonyi & Champneys); the telescopic example below is one.

Check: for the rigid body the condition is `tan² φ < (1 + ℓ²/r²) / 3`, as in `Critical.lean`.

## Numerical evidence

`numerics/explore_mechanisms.py`, `m = g = 1`; the measured value comes from integrated orbits, not from the formula.

| Mechanism | `μC / μmin` | formula | measured |
|---|---|---|---|
| uniform rod | 1.1547 | 1.5396 | 1.5394 |
| telescopic (`0 < φ < π/2`) | 1.1324 | 1.4067 | 1.4065 |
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
| compass biped, three sets of masses, free leg hanging down | `< 0` | no jamming state found near this configuration below about `1.10` to `1.12 μmin` |
| the same bipeds, free leg pointing up (same `μmin`) | `> 0` | jamming states at `1.002 μmin` |

The biped model was checked by a hand calculation (stance leg horizontal, point masses). The numerator `N_B` printed in the
appendix of Or (2014) disagrees with it, the denominator agrees; the printed formula seems to contain an error. We
could not compare with the value `μmin ≈ 0.5533` of that paper, because we did not find its parameter values in the text.

## What is known

- Champneys & Várkonyi (2016), Section 5.1, and Nordmark, Várkonyi & Champneys (2018): phase portraits near `p = b = 0` for
  systems with any number of degrees of freedom, with the coefficients `α₁, α₂, α₃` taken constant to leading order.
  The condition above is `α₁ < α₃ < 0` written out. The local classification is theirs.
- Kristiansen & Hogan (2018): formula for rigid bodies.
- Peiret, Kövecses & Font-Llagunes (2019), Eq. (36): the friction coefficient `μjam` at which the paradox starts in a given
  configuration, for any mechanism with one contact, also in 3D. For planar mechanisms it is our `μP`, so **that formula is
  not new**. The paper treats one instant only: no motion that approaches the singular state, no analogue of `μC`.
- Not found (searches of 2026-12-24): the explicit condition in terms of `X, Y, K`, and the gap statement. Known only from
  the abstract: Burns & Piiroinen (2017, 10.1115/1.4037033), a graphical and numerical study of a double pendulum; Kuang &
  Shen (2019, 10.1016/j.euromechsol.2019.103811), a numerical study of a biped; the P-R manipulator.
- **One shape variable:** a mechanism that can turn freely has its orientation among the shape variables, so for `n = 1` it is
  a rigid body. Other cases need a foot that does not turn, like the pendulum on a slider. The examples in the table above are
  abstract functions, not linkages.
- Or & Rimon (2012), Proposition 4.3 and Theorem 1: `μC = (2/√3) μmin` for a pendulum on a slider (IPOS), by linearization.
- **Or (2014), Conclusion:** generalizing the explicit expressions of `μmin` and `μC` to `n` degrees of freedom "is currently
  an open problem"; the biped was studied only numerically. The searches of 2026-12-24 found no later solution.

## Plan

1. Definitions (`Mechanism`, slip motion): done, approved.
2. Force equation `d/dt N` for a general mechanism; condition 1, "only if".
3. The gap statement (done). 4. Existence of diverging motions (done).
5. A concrete two-link arm in Lean (done). 6. The converse for motions (done, up to equality).
7. Paper draft: `paper4/main.tex` (done, reviewed twice by Astra).
8. Possible extension: motor torques `Q(φ, w)` in the shape equation. The local theorems should carry over; the converse needs an
   energy bound for bounded torques. This changes the approved definition `Mechanism`, so ask first. Two contacts, impacts of
   mechanisms, 3D and compliance are separate projects.
