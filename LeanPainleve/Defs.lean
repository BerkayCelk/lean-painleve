import Mathlib

/-!
# Sliding rigid body in unilateral contact with a rough floor

A rigid body (mass `m`, radius of gyration `r` about its centre of mass) touches the floor at the
point `P`. The centre of mass has distance `l` from `P`, and the line from `P` to it makes the angle
`θ` with the floor. The uniform rod of length `2 * l` is the case `r = l / √3`, see
`LeanPainleve/UniformRod.lean`. At the instant considered `P` slides in the negative `x` direction,
so the Coulomb friction force on the body is `F = μ * N`. Signs follow `docs/DERIVATION.md`.

`P` is a fixed point of the body, such as a sharp tip; a curved surface, whose contact point moves
along the body, is not covered. The contact conditions are stated for accelerations, which
presupposes that the height of `P` and its normal velocity are both zero at this instant; impacts
are not modelled. Physically `0 ≤ μ`; the theorems do not need this hypothesis.
-/

namespace LeanPainleve

open Real

/-- Newton-Euler equations and Coulomb sliding friction at one instant.

Parameters: mass `m`, radius of gyration `r`, distance `l` from the contact point to the centre of
mass, gravity `g`, friction coefficient `μ`, angle `θ`, angular velocity `ω`. Unknowns: tangential
and normal acceleration `a`, `aₙ` of the contact point, angular acceleration `α`, normal force `N`,
friction force `F`. -/
structure SlidingDynamics (m r l g μ θ ω a aₙ α N F : ℝ) : Prop where
  /-- Horizontal momentum balance of the centre of mass. -/
  newton_x : m * (a - l * cos θ * ω ^ 2 - l * sin θ * α) = F
  /-- Vertical momentum balance of the centre of mass. -/
  newton_y : m * (aₙ + l * cos θ * α - l * sin θ * ω ^ 2) = N - m * g
  /-- Moment balance about the centre of mass, with inertia `m * r ^ 2`. -/
  euler : m * r ^ 2 * α = l * (F * sin θ - N * cos θ)
  /-- Coulomb friction for a contact point sliding in the negative `x` direction. -/
  coulomb : F = μ * N

/-- The dynamics together with unilateral contact: the floor only pushes, the point does not
accelerate into the floor, and the force vanishes if the point accelerates away from it. -/
structure SlidingContact (m r l g μ θ ω a aₙ α N F : ℝ) : Prop
    extends SlidingDynamics m r l g μ θ ω a aₙ α N F where
  /-- The floor does not pull. -/
  normal_nonneg : 0 ≤ N
  /-- The contact point does not accelerate into the floor. -/
  accel_nonneg : 0 ≤ aₙ
  /-- Contact is maintained or the normal force vanishes. -/
  complementarity : N * aₙ = 0

/-- Some accelerations and contact forces are consistent with the given state of the body. -/
def HasConsistentSolution (m r l g μ θ ω : ℝ) : Prop :=
  ∃ a aₙ α N F, SlidingContact m r l g μ θ ω a aₙ α N F

end LeanPainleve
