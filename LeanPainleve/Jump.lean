import LeanPainleve.Impulse

/-!
# The velocity jump of a paradoxical state

The limit of the time steps in `LeanPainleve/Impulse.lean` is a jump at one instant (`h = 0`): the
contact point comes to rest, and the angular velocity changes. This jump obeys the impulse laws and
loses kinetic energy. After it, the contact point is at rest, and consistent accelerations and
contact forces exist again.
-/

namespace LeanPainleve

open Real

variable {m r l g μ θ ω u v h Λt Λn ω' u' v' : ℝ}

/-- Kinetic energy of the body, from the velocity `(u, v)` of the contact point and the angular
velocity `ω`. -/
noncomputable def kineticEnergy (m r l θ ω u v : ℝ) : ℝ :=
  m / 2 * ((u - l * sin θ * ω) ^ 2 + (v + l * cos θ * ω) ^ 2) + m * r ^ 2 / 2 * ω ^ 2

/-- **A velocity jump that obeys the impulse laws does not increase the kinetic energy.** -/
theorem ImpulseStep.kineticEnergy_le (hm : 0 < m)
    (H : ImpulseStep m r l g μ θ ω u v 0 Λt Λn ω' u' v') :
    kineticEnergy m r l θ ω' u' v' ≤ kineticEnergy m r l θ ω u v := by
  have hx := H.newton_x
  have hy := H.newton_y
  have he := H.euler
  have hf : Λt * u' ≤ 0 := by
    obtain hu | hu | hu := lt_trichotomy u' 0
    · rw [H.slides_left hu]
      exact mul_nonpos_of_nonneg_of_nonpos
        ((abs_nonneg _).trans H.cone) hu.le
    · simp [hu]
    · rw [H.slides_right hu]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 ((abs_nonneg _).trans H.cone)) hu.le
  have key : kineticEnergy m r l θ ω u v = kineticEnergy m r l θ ω' u' v' - Λt * u' - Λn * v' +
      kineticEnergy m r l θ (ω' - ω) (u' - u) (v' - v) := by
    simp only [kineticEnergy]
    linear_combination -(u' - l * sin θ * ω') * hx - (v' + l * cos θ * ω') * hy - ω' * he
  have hpos : 0 ≤ kineticEnergy m r l θ (ω' - ω) (u' - u) (v' - v) := by
    rw [kineticEnergy]; positivity
  linarith [H.complementarity]

/-- **The jump of a paradoxical state** obeys the impulse laws: the normal impulse `stopImpulse` brings
the contact point to rest. -/
theorem exists_jump (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hμ : μP r l θ ≤ μ) (hu : u < 0) (g ω : ℝ) :
    ∃ Λt ω', ImpulseStep m r l g μ θ ω u 0 0 Λt (stopImpulse m r l θ u) ω' 0 0 := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hn := stopImpulse_pos (r := r) hm hl h₀ h₁ hu
  have hsum : 0 < r ^ 2 + l ^ 2 := by positivity
  have ht : μP r l θ * stopImpulse m r l θ u = m * (r ^ 2 + l ^ 2 * cos θ ^ 2) * (-u) /
      (r ^ 2 + l ^ 2) := by
    rw [μP, stopImpulse]
    field_simp
  have hP : 0 < μP r l θ := by rw [μP]; positivity
  refine ⟨μP r l θ * stopImpulse m r l θ u, ω + l * sin θ * (-u) / (r ^ 2 + l ^ 2), ?_, ?_, ?_, hn.le,
    le_rfl, by simp, ?_, by simp, by simp⟩
  · rw [ht]
    field_simp
    linear_combination (u * l ^ 2) * sin_sq_add_cos_sq θ
  · rw [stopImpulse]
    field_simp
    ring
  · rw [ht, stopImpulse]
    field_simp
    ring
  · rw [abs_of_nonneg (mul_nonneg hP.le hn.le)]
    gcongr

/-- The kinetic energy that is lost when the contact point is stopped from the velocity `u`. The angular
velocity after the jump is the one of `exists_jump`. -/
theorem kineticEnergy_stop (hr : 0 < r) (m l θ ω u : ℝ) :
    kineticEnergy m r l θ ω u 0 -
        kineticEnergy m r l θ (ω + l * sin θ * (-u) / (r ^ 2 + l ^ 2)) 0 0 =
      m * u ^ 2 * (r ^ 2 + l ^ 2 * cos θ ^ 2) / (2 * (r ^ 2 + l ^ 2)) := by
  have hsum : r ^ 2 + l ^ 2 ≠ 0 := by positivity
  rw [kineticEnergy, kineticEnergy]
  field_simp
  have hs : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  ring_nf
  simp only [hs, show sin θ ^ 3 = sin θ * (1 - cos θ ^ 2) by rw [← hs]; ring,
    show sin θ ^ 4 = (1 - cos θ ^ 2) ^ 2 by rw [← hs]; ring]
  ring

/-- Accelerations and contact forces at an instant at which the contact point is at rest on the
floor. The friction force opposes the sliding that begins, and is bounded by `μ * N` otherwise. -/
structure RestContact (m r l g μ θ ω a aₙ α N F : ℝ) : Prop where
  /-- Horizontal momentum balance of the centre of mass. -/
  newton_x : m * (a - l * cos θ * ω ^ 2 - l * sin θ * α) = F
  /-- Vertical momentum balance of the centre of mass. -/
  newton_y : m * (aₙ + l * cos θ * α - l * sin θ * ω ^ 2) = N - m * g
  /-- Moment balance about the centre of mass. -/
  euler : m * r ^ 2 * α = l * (F * sin θ - N * cos θ)
  /-- The floor does not pull. -/
  normal_nonneg : 0 ≤ N
  /-- The contact point does not accelerate into the floor. -/
  accel_nonneg : 0 ≤ aₙ
  /-- Contact is maintained or the normal force vanishes. -/
  complementarity : N * aₙ = 0
  /-- Coulomb's law: bound for the friction force. -/
  cone : |F| ≤ μ * N
  /-- Coulomb's law if the point starts to slide in the negative direction. -/
  starts_left : a < 0 → F = μ * N
  /-- Coulomb's law if the point starts to slide in the positive direction. -/
  starts_right : 0 < a → F = -(μ * N)

/-- **There is no paradox for a contact point at rest**: consistent accelerations and contact forces
exist for every friction coefficient, angle and angular velocity. -/
theorem exists_restContact (hm : 0 < m) (hr : 0 < r) (hμ : 0 ≤ μ) (l g θ ω : ℝ) :
    ∃ a aₙ α N F, RestContact m r l g μ θ ω a aₙ α N F := by
  obtain ⟨Λt, Λn, ω', u', v', H⟩ := exists_impulseStep hm hr hμ l g θ ω 0 0 1
  refine ⟨u', v', ω' - ω, Λn, Λt, ?_, ?_, H.euler, H.impulse_nonneg, H.velocity_nonneg,
    H.complementarity, H.cone, H.slides_left, H.slides_right⟩
  · linear_combination H.newton_x
  · linear_combination H.newton_y

/-- **A paradoxical state can be continued**: it has no consistent contact force, but a jump that
obeys the impulse laws brings the contact point to rest without increasing the kinetic energy, and
the state after the jump has consistent accelerations and contact forces. -/
theorem paradox_continuation (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) (hμ : μP r l θ ≤ μ) (hu : u < 0) :
    ¬ HasConsistentSolution m r l g μ θ ω ∧
      ∃ Λt ω', ImpulseStep m r l g μ θ ω u 0 0 Λt (stopImpulse m r l θ u) ω' 0 0 ∧
        kineticEnergy m r l θ ω' 0 0 ≤ kineticEnergy m r l θ ω u 0 ∧
        ∃ a aₙ α N F, RestContact m r l g μ θ ω' a aₙ α N F := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hP : 0 < μP r l θ := by rw [μP]; positivity
  obtain ⟨Λt, ω', H⟩ := exists_jump hm hr hl h₀ h₁ hμ hu g ω
  exact ⟨no_solution_of_μP_le hm hr hl h₀ h₁ hg hμ, Λt, ω', H, H.kineticEnergy_le hm,
    exists_restContact hm hr (hP.le.trans hμ) l g θ ω'⟩

end LeanPainleve
