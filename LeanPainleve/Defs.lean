import Mathlib

/-!
# Sliding rod in unilateral contact with a rough floor

A uniform rigid rod (length `2 * l`, mass `m`) touches the floor with its lower end `P` and makes
the angle `θ` with it. At the instant considered `P` slides in the negative `x` direction, so the
Coulomb friction force on the rod is `F = μ * N`. Signs follow `docs/DERIVATION.md`.

The contact conditions are stated for accelerations, which presupposes that the height of `P` and
its normal velocity are both zero at this instant; impacts are not modelled. Physically `0 ≤ μ`; the
theorems do not need this hypothesis.
-/

namespace LeanPainleve

open Real

/-- Newton-Euler equations and Coulomb sliding friction at one instant.

Parameters: mass `m`, half length `l`, gravity `g`, friction coefficient `μ`, angle `θ`, angular
velocity `ω`. Unknowns: tangential and normal acceleration `a`, `aₙ` of the contact end, angular
acceleration `α`, normal force `N`, friction force `F`. -/
structure SlidingDynamics (m l g μ θ ω a aₙ α N F : ℝ) : Prop where
  /-- Horizontal momentum balance of the centre of mass. -/
  newton_x : m * (a - l * cos θ * ω ^ 2 - l * sin θ * α) = F
  /-- Vertical momentum balance of the centre of mass. -/
  newton_y : m * (aₙ + l * cos θ * α - l * sin θ * ω ^ 2) = N - m * g
  /-- Moment balance about the centre of mass, with inertia `m * l ^ 2 / 3`. -/
  euler : m * l ^ 2 / 3 * α = l * (F * sin θ - N * cos θ)
  /-- Coulomb friction for an end sliding in the negative `x` direction. -/
  coulomb : F = μ * N

/-- The dynamics together with unilateral contact: the floor only pushes, the end does not
accelerate into the floor, and the force vanishes if the end accelerates away from it. -/
structure SlidingContact (m l g μ θ ω a aₙ α N F : ℝ) : Prop
    extends SlidingDynamics m l g μ θ ω a aₙ α N F where
  /-- The floor does not pull. -/
  normal_nonneg : 0 ≤ N
  /-- The contact end does not accelerate into the floor. -/
  accel_nonneg : 0 ≤ aₙ
  /-- Contact is maintained or the normal force vanishes. -/
  complementarity : N * aₙ = 0

/-- Some accelerations and contact forces are consistent with the given state of the rod. -/
def HasConsistentSolution (m l g μ θ ω : ℝ) : Prop :=
  ∃ a aₙ α N F, SlidingContact m l g μ θ ω a aₙ α N F

end LeanPainleve
