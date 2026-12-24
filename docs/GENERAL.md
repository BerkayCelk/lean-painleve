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
8. Extensions: space, motors, two contacts, impacts, compliance (Lean done, see below; definitions wait for approval).

## Extensions (branch `extensions`)

New definition `SpatialMechanism E H`: the horizontal space `H` is any inner product space, the shape coordinates are valid on an
open set, and a generalised force `Q(φ, w)` acts on the shape. `Mechanism` is unchanged.

**Space.** The friction `-(μ N / ‖v‖) v` depends on the direction of `v`, and `N` turns this direction. So `p' = α₁ - α₄ N` with
`α₄ = turnRate = (μ / ‖v‖) ⟨DX G, c_⊥⟩`, `c = DX K⁻¹ ∇Y`. In the plane `α₄ = 0`.
- `p = 0`, `b < 0`, `α₄ > 0`: every slip motion that starts close with `p > 0` reaches `p = 0` in finite time `T`, and
  `N √(T - t) → √(-b / (2 α₄))` (`exists_diverging_slipMotion`). No jam state is needed.
- `α₄ < 0`: no slip motion with `p > 0` tends to the state (`SlipMotion.not_tendsto`).
- One shape variable: `α₄ = -(μ / (m K ‖v‖)) ‖X'_⊥‖² ≤ 0` (`turnRate_one_shape`; example `railMechanism`).
- Rod: `α₄ > 0` for every sliding direction outside its vertical plane. Diverging forces for every `μ > μmin`
  (`rodInSpace.exists_diverging`), bounded forces for `μ < μmin` (`rodInSpace.force_bounded`). So the critical value is `μmin`,
  not `(2/√3) μmin` as in the plane.

**Rigid bodies in space** (`RigidBody*.lean`; no coordinates for the orientation, everything in the body frame). `resp` is the
acceleration of `P` caused by a force at `P`: symmetric, positive definite, smallest eigenvalue `λ₁ = 1/m` with eigenvector
`d` (from `P` to the centre of mass), then `λ₂ ≤ λ₃`, and `λ₁ < λ₂`. Let `μMin = 2 √(λ₁ λ₃) / (λ₃ - λ₁)`.
- For every body and every `μ > μMin` the force diverges in finite time for starting states in an open set, with the centre of
  mass above `P` (`RigidBody.exists_diverging`). For `μ < μMin` the force of every slip motion is bounded
  (`RigidBody.SlipMotion.force_bounded`). So `μC = μmin` for every rigid body in space, while the plane has a gap.
- For every `μ > μMin`: `turnRate ≥ 0` at all singular states iff `λ₂ = λ₃` (`forall_turnRate_nonneg_iff`; rod, body with rotational
  symmetry about `d`). Then `turnRate = (μ/‖v‖) λ₃ δ ‖d_⊥‖²` with `δ = (λ₃ - λ₁)/‖d‖²` and the part `d_⊥` of `d` perpendicular to `n`
  and `v`. If `λ₂ < λ₃`, attracting and repelling states both exist, even for the same orientation (`exists_both_of_lt`).
- If all moments of inertia about axes perpendicular to `d` are equal, `μMin` is the value of the plane (`μMin_eq_of_inertia`).
- `μMin` ranges over all orientations of the body, so the shape of the body has to allow contact at `P` in these orientations.

**Mechanisms in space, any number of shape variables** (`SpatialOnset.lean`). Let `S` be the horizontal response to horizontal impulses. If
`S c` is not a multiple of `c` at a shape, there are attracting and repelling singular states for all `μ` slightly above the onset
at this shape (`Skew.eventually_both`). If these shapes are dense, the infimum of the `μ` with attracting singular states is
the infimum of the onset (`sInf_attracting_eq`). One shape variable: `S c` is always a multiple of `c`, consistent with the result above.

**Motors.** A torque does not change `p`. Some torque makes every state consistent (`exists_torque`). Torques in the joints
suffice iff `K⁻¹ ∇Y` is not a multiple of the rigid rotation (`exists_joint_torque_iff`). With torques of bounded power per energy
the velocities stay bounded, and so does the force if `p ≥ δ > 0` (`SlipMotion.exists_force_bound`). In the plane, a feedback
torque keeps the force constant through `p = 0` (`exists_forceControl_slipMotion`). For `p < 0` lift-off is a second
consistent solution, and with a compliant floor this control should be unstable (not studied).

**Two contacts.** `a = P N + b` with a `2 × 2` matrix, `p₁₁, p₂₂ > 0`. Some load has no consistent contact iff `p₁₂ < 0`, `p₂₁ < 0` and
`det P ≤ 0` (`forall_exists_contactPair_iff`). For a rigid body on one flat floor `det P = (x₁ - x₂)² / (m J) > 0`, so this does not happen. A
ladder on a rough floor against a smooth wall has no consistent contact during slow sliding if
`1 + r²/ℓ² ≤ μ₁ sin 2θ`; uniform ladder at 45°: from `4/3` on, while the lower contact alone needs `5/3`.

**Impacts** (planar). An impulse always exists, does not increase the kinetic energy, and is unique if `P` approaches the floor. During slip
along the floor a nonzero impulse exists iff `p ≤ 0`; for `p ≤ 0` one stops `P`, and then a consistent contact exists
(`paradox_continuation`).

**Compliance** (planar, elastic floor `N = k max(0, -y)`). A slip motion starts at every state. For `p < 0`, `b < 0` it lasts less than any
given `ε > 0` if `k` is large (`exists_stiffness`). Numerically the time behaves like
`log k / (2 √(-p k))`, the rate of the exponential growth of `y`; the proof only shows that it tends to zero.

**Motions for all time** (planar rigid body, one contact; `WeakMotion.lean`, `TimeStepping.lean`, `SchemeLimit.lean`, `GlobalMotion.lean`,
`ForcedImpulse.lean`). The normal force is a measure `Λ` on the time axis, the friction has a density `f` with respect to it. The laws are
Newton, Euler, `y ≥ 0`, `y = 0` and `v = 0` where `Λ` acts, Coulomb's law for the velocity after a possible impact.
- For all `m, r > 0`, `ℓ, g, μ ≥ 0` and every initial state with `y ≥ 0` such a motion exists for all `t ≥ 0` (`exists_weakMotion`).
- Proof: time steps of length `h` with an inelastic impulse at contact. The energy bounds the velocities by `R + g t`, and so the sum of the
  impulses. Helly's theorem gives a subsequence that converges at almost every time. Coulomb's law passes to the limit because of
  `Steps.friction_right`: if the point slides to the right at the end of a short interval, every impulse in it had full friction to the left.
- At a point mass of `Λ` the law of impact holds (`WeakMotion.impact`).
- If `p < 0`, `b < 0`, `v = 0`, `y = 0` and the point slides, every such motion has an impulse at this moment (`WeakMotion.impulse_of_paradox`).
  This is the impact without collision. It is a theorem here and not an additional law.
- Not claimed: uniqueness. With `p < 0`, `b > 0` there are several motions.

This is the theorem of Stewart (1998) for this body; the theorem of Stewart covers general systems.

Known before:
- Stewart (1998, ARMA 145, 215-260): convergence of a time stepping scheme and existence of solutions as measure differential inclusions,
  including Painlevé's problem. New here is only the machine-checked proof (no earlier one found) and possibly the short argument
  for Coulomb's law with one contact.
- Cheesman, Hogan & Kristiansen (2021, arXiv 2110.14324): slender rod in 3D, formula for `p'` at `p = 0`, and an open set of initial
  conditions that reach the inconsistent states for `μ > μP`; regularization in Proc. R. Soc. A 2023 (10.1098/rspa.2023.0419). Our result for the rod is the version for
  the exact equations with the growth rate, and the bound below `μmin`.
- Champneys & Várkonyi (2016, arXiv 1601.03545), Section 7: force equation for a general system in space, precise calculations only
  for the slender rod, which crosses `p = 0` transversely; "much less is known" about the fully three-dimensional case.
- Várkonyi (arXiv 1602.04043): systems with two contacts. Hogan & Kristiansen (2017, arXiv 1610.00143): impact without collision by
  regularization. arXiv 1907.04070: control of a robotic system with the paradox.
- Not found: `turnRate` for general mechanisms, its sign for one shape variable, the growth rate `(T - t)^(-1/2)`, `μMin` in terms
  of the eigenvalues and the classification of rigid bodies. To be checked by
  an expert.
