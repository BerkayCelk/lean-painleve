import LeanPainleve.Inconsistency
import LeanPainleve.ContactStep

/-!
# One time step with contact impulses for the sliding body

A time step of length `h` for the rigid body of `LeanPainleve/Defs.lean`, on velocity level and with
the geometry frozen at the start of the step. The unknown is the impulse of the contact force
during the step; the friction direction is the one at the end of the step. The contact point is
assumed to be on the floor. Such a step always exists, also in states without a consistent force.

Let the contact point slide with `v = 0` and `l * sin θ * ω ^ 2 < g`. For `h → 0` there are two cases. If
the state has a consistent force, the impulse is `h` times this force. In the paradoxical states the
impulse has a positive limit, and the contact point is at rest after the step.

These are statements about single steps. The convergence of many steps to a motion is not proved.
For `h = 0` the laws also allow the impulse zero; the limit of the steps selects the positive one.
-/

namespace LeanPainleve

open Real Set Filter Topology

/-- One implicit time step of length `h` from the state with angle `θ`, angular velocity `ω` and
velocity `(u, v)` of the contact point. `Λt`, `Λn` are the contact impulses, and `ω'`, `u'`, `v'` are the
velocities at the end of the step. -/
structure ImpulseStep (m r l g μ θ ω u v h Λt Λn ω' u' v' : ℝ) : Prop where
  /-- Horizontal momentum balance of the centre of mass. -/
  newton_x : m * (u' - u - h * (l * cos θ * ω ^ 2) - l * sin θ * (ω' - ω)) = Λt
  /-- Vertical momentum balance of the centre of mass. -/
  newton_y : m * (v' - v + l * cos θ * (ω' - ω) - h * (l * sin θ * ω ^ 2)) = Λn - h * (m * g)
  /-- Moment balance about the centre of mass. -/
  euler : m * r ^ 2 * (ω' - ω) = l * (Λt * sin θ - Λn * cos θ)
  /-- The floor does not pull. -/
  impulse_nonneg : 0 ≤ Λn
  /-- The contact point does not move into the floor. -/
  velocity_nonneg : 0 ≤ v'
  /-- An impulse acts only if the contact point stays on the floor. -/
  complementarity : Λn * v' = 0
  /-- Coulomb's law: bound for the friction impulse. -/
  cone : |Λt| ≤ μ * Λn
  /-- Coulomb's law for sliding in the negative direction. -/
  slides_left : u' < 0 → Λt = μ * Λn
  /-- Coulomb's law for sliding in the positive direction. -/
  slides_right : 0 < u' → Λt = -(μ * Λn)

/-- Response of the tangential velocity to the tangential impulse. -/
noncomputable def respT (m r l θ : ℝ) : ℝ := (1 + l ^ 2 / r ^ 2 * sin θ ^ 2) / m

/-- Response of the tangential velocity to the normal impulse, and conversely. -/
noncomputable def respTN (m r l θ : ℝ) : ℝ := -(l ^ 2 / r ^ 2 * (sin θ * cos θ)) / m

/-- Response of the normal velocity to the normal impulse. -/
noncomputable def respN (m r l θ : ℝ) : ℝ := (1 + l ^ 2 / r ^ 2 * cos θ ^ 2) / m

variable {m r l g μ θ ω u v h Λt Λn ω' u' v' : ℝ}

theorem respN_pos (hm : 0 < m) : 0 < respN m r l θ := by
  rw [respN]; positivity

theorem resp_det (hm : 0 < m) (hr : 0 < r) :
    respT m r l θ * respN m r l θ - respTN m r l θ ^ 2 = (r ^ 2 + l ^ 2) / (r ^ 2 * m ^ 2) := by
  rw [respT, respN, respTN]
  field_simp
  linear_combination (r ^ 2 * l ^ 2) * sin_sq_add_cos_sq θ

theorem resp_sq_lt (hm : 0 < m) (hr : 0 < r) :
    respTN m r l θ ^ 2 < respT m r l θ * respN m r l θ := by
  have h1 : 0 < (r ^ 2 + l ^ 2) / (r ^ 2 * m ^ 2) := by positivity
  linarith [resp_det (l := l) (θ := θ) hm hr]

theorem respN_add (hm : 0 < m) :
    respN m r l θ + μ * respTN m r l θ = contactCoeff r l μ θ / m := by
  rw [respN, respTN, contactCoeff]
  field_simp
  ring

/-- The step of the body is a contact step for the velocities of the contact point. -/
theorem ImpulseStep.contactStep (hm : 0 < m) (hr : 0 < r)
    (H : ImpulseStep m r l g μ θ ω u v h Λt Λn ω' u' v') :
    ContactStep (respT m r l θ) (respTN m r l θ) (respN m r l θ) μ (u + h * (l * cos θ * ω ^ 2))
      (v - h * (g - l * sin θ * ω ^ 2)) Λt Λn u' v' := by
  have hω : ω' - ω = l * (Λt * sin θ - Λn * cos θ) / (m * r ^ 2) := by
    rw [eq_div_iff (by positivity), ← H.euler]; ring
  have hx : u' - u - h * (l * cos θ * ω ^ 2) - l * sin θ * (ω' - ω) = Λt / m := by
    rw [eq_div_iff hm.ne', ← H.newton_x]; ring
  have hy : v' - v + l * cos θ * (ω' - ω) - h * (l * sin θ * ω ^ 2) = Λn / m - h * g := by
    field_simp
    linear_combination H.newton_y
  refine ⟨?_, ?_, H.impulse_nonneg, H.velocity_nonneg, H.complementarity, H.cone, H.slides_left,
    H.slides_right⟩
  · rw [hω] at hx
    have : u' = u + h * (l * cos θ * ω ^ 2) +
        l * sin θ * (l * (Λt * sin θ - Λn * cos θ) / (m * r ^ 2)) + Λt / m := by linarith
    rw [this, respT, respTN]
    field_simp
    ring
  · rw [hω] at hy
    have : v' = v + h * (l * sin θ * ω ^ 2) -
        l * cos θ * (l * (Λt * sin θ - Λn * cos θ) / (m * r ^ 2)) + Λn / m - h * g := by linarith
    rw [this, respN, respTN]
    field_simp
    ring

/-- **One time step always exists**: for a body with its contact point on the floor, and for every
step length, there are contact impulses that satisfy all the laws of the step. -/
theorem exists_impulseStep (hm : 0 < m) (hr : 0 < r) (hμ : 0 ≤ μ) (l g θ ω u v h : ℝ) :
    ∃ Λt Λn ω' u' v', ImpulseStep m r l g μ θ ω u v h Λt Λn ω' u' v' := by
  obtain ⟨Λt, Λn, u', v', H⟩ := exists_contactStep (respN_pos (r := r) (l := l) (θ := θ) hm)
    (resp_sq_lt hm hr) hμ (u + h * (l * cos θ * ω ^ 2)) (v - h * (g - l * sin θ * ω ^ 2))
  refine ⟨Λt, Λn, ω + l * (Λt * sin θ - Λn * cos θ) / (m * r ^ 2), u', v', ?_, ?_, ?_,
    H.impulse_nonneg, H.velocity_nonneg, H.complementarity, H.cone, H.slides_left, H.slides_right⟩
  · rw [H.tangential, respT, respTN]
    field_simp
    ring
  · rw [H.normal, respN, respTN]
    field_simp
    ring
  · field_simp
    ring

/-- The step is unique if gravity presses the contact point, which is on the floor, downwards. -/
theorem ImpulseStep.unique {Λt₂ Λn₂ ω₂ u₂ v₂ : ℝ} (hm : 0 < m) (hr : 0 < r) (hμ : 0 ≤ μ)
    (hh : 0 < h) (hg : l * sin θ * ω ^ 2 < g)
    (H : ImpulseStep m r l g μ θ ω u 0 h Λt Λn ω' u' v')
    (H₂ : ImpulseStep m r l g μ θ ω u 0 h Λt₂ Λn₂ ω₂ u₂ v₂) :
    Λt₂ = Λt ∧ Λn₂ = Λn ∧ ω₂ = ω' ∧ u₂ = u' ∧ v₂ = v' := by
  have hv : 0 - h * (g - l * sin θ * ω ^ 2) < 0 := by linarith [mul_pos hh (sub_pos.2 hg)]
  obtain ⟨h1, h2, h3, h4⟩ :=
    (H.contactStep hm hr).unique (H₂.contactStep hm hr) (resp_sq_lt hm hr) hμ hv
  refine ⟨h1, h2, ?_, h3, h4⟩
  have h5 := H.euler
  have h6 := H₂.euler
  rw [h1, h2, ← h5] at h6
  linarith [mul_left_cancel₀ (by positivity : m * r ^ 2 ≠ 0) h6]

/-- The normal impulse that brings the contact point, sliding with velocity `u < 0`, to rest without
normal velocity. -/
noncomputable def stopImpulse (m r l θ u : ℝ) : ℝ :=
  m * l ^ 2 * (sin θ * cos θ) * (-u) / (r ^ 2 + l ^ 2)

theorem stopImpulse_pos (hm : 0 < m) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) (hu : u < 0) :
    0 < stopImpulse m r l θ u := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hu' := neg_pos.2 hu
  rw [stopImpulse]
  positivity

/-- **In a paradoxical state the contact point is at rest at the end of every short time step.** -/
theorem ImpulseStep.stops (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) (hμ : μP r l θ ≤ μ) (hh : 0 < h)
    (hu : u + h * (l * cos θ * ω ^ 2) ≤ 0)
    (H : ImpulseStep m r l g μ θ ω u 0 h Λt Λn ω' u' v') :
    u' = 0 ∧ v' = 0 ∧ Λn = stopImpulse m r l θ u + h *
      (m * ((r ^ 2 + l ^ 2 * sin θ ^ 2) * (g - l * sin θ * ω ^ 2) -
        l ^ 2 * (sin θ * cos θ) * (l * cos θ * ω ^ 2)) / (r ^ 2 + l ^ 2)) := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hμ₀ : 0 < μ := lt_of_lt_of_le (by rw [μP]; positivity) hμ
  have hv : 0 - h * (g - l * sin θ * ω ^ 2) < 0 := by linarith [mul_pos hh (sub_pos.2 hg)]
  have K := H.contactStep hm hr
  have hp : respN m r l θ + μ * respTN m r l θ ≤ 0 := by
    rw [respN_add hm]
    exact div_nonpos_of_nonpos_of_nonneg ((contactCoeff_nonpos_iff hr hl h₀ h₁).2 hμ) hm.le
  have hB : respTN m r l θ < 0 := by
    rw [respTN, neg_div]
    exact neg_neg_of_pos (by positivity)
  have hA : 0 < respT m r l θ := by rw [respT]; positivity
  have hC : 0 < respN m r l θ := respN_pos hm
  have hu' := K.eq_zero_of hv hp (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg hu (by linarith [mul_neg_of_pos_of_neg hμ₀ hB]))
    (mul_nonpos_of_nonneg_of_nonpos (by linarith [mul_pos hA hμ₀]) hv.le))
  refine ⟨hu', K.velocity_eq_zero hv, ?_⟩
  have h1 := (K.of_eq_zero hv hu').2
  rw [resp_det hm hr, respT, respTN] at h1
  rw [stopImpulse]
  field_simp at h1 ⊢
  linear_combination h1

/-- **Impact without collision, as the limit of time steps**: in a paradoxical state the normal impulse
of a step tends to `stopImpulse`, which is positive, as the step length tends to zero. -/
theorem tendsto_impulse_of_paradox {Λt Λn ω' u' v' : ℝ → ℝ} (hm : 0 < m) (hr : 0 < r) (hl : 0 < l)
    (h₀ : 0 < θ) (h₁ : θ < π / 2) (hg : l * sin θ * ω ^ 2 < g) (hμ : μP r l θ ≤ μ) (hu : u < 0)
    (H : ∀ᶠ h in 𝓝[>] 0, ImpulseStep m r l g μ θ ω u 0 h (Λt h) (Λn h) (ω' h) (u' h) (v' h)) :
    Tendsto Λn (𝓝[>] 0) (𝓝 (stopImpulse m r l θ u)) ∧ ∀ᶠ h in 𝓝[>] 0, u' h = 0 := by
  have hcont : Tendsto (fun h ↦ u + h * (l * cos θ * ω ^ 2)) (𝓝[>] 0) (𝓝 u) := by
    have : ContinuousAt (fun h ↦ u + h * (l * cos θ * ω ^ 2)) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hall : ∀ᶠ h in 𝓝[>] 0, u' h = 0 ∧ v' h = 0 ∧ Λn h = stopImpulse m r l θ u + h *
      (m * ((r ^ 2 + l ^ 2 * sin θ ^ 2) * (g - l * sin θ * ω ^ 2) -
        l ^ 2 * (sin θ * cos θ) * (l * cos θ * ω ^ 2)) / (r ^ 2 + l ^ 2)) := by
    filter_upwards [H, hcont.eventually_lt_const hu, self_mem_nhdsWithin] with h h1 h2 h3
    exact h1.stops hm hr hl h₀ h₁ hg hμ h3 h2.le
  refine ⟨?_, hall.mono fun h h1 ↦ h1.1⟩
  refine Tendsto.congr' (hall.mono fun h h1 ↦ h1.2.2.symm) ?_
  generalize m * ((r ^ 2 + l ^ 2 * sin θ ^ 2) * (g - l * sin θ * ω ^ 2) -
    l ^ 2 * (sin θ * cos θ) * (l * cos θ * ω ^ 2)) / (r ^ 2 + l ^ 2) = c
  have : ContinuousAt (fun h ↦ stopImpulse m r l θ u + h * c) 0 := by fun_prop
  simpa using this.tendsto.mono_left nhdsWithin_le_nhds

/-- If the state has a consistent contact force, short time steps reproduce it: the impulse is `h`
times the force, and the contact point keeps sliding. -/
theorem impulse_eq_of_consistent {Λt Λn ω' u' v' : ℝ → ℝ} (hm : 0 < m) (hr : 0 < r) (hl : 0 < l)
    (h₀ : 0 < θ) (h₁ : θ < π / 2) (hg : l * sin θ * ω ^ 2 < g) (hμ₀ : 0 ≤ μ) (hμ : μ < μP r l θ)
    (hu : u < 0)
    (H : ∀ᶠ h in 𝓝[>] 0, ImpulseStep m r l g μ θ ω u 0 h (Λt h) (Λn h) (ω' h) (u' h) (v' h)) :
    ∀ᶠ h in 𝓝[>] 0, u' h < 0 ∧
      Λn h = h * (m * (g - l * sin θ * ω ^ 2) / contactCoeff r l μ θ) := by
  have hb := (contactCoeff_pos_iff hr hl h₀ h₁).2 hμ
  have hp : 0 < respN m r l θ + μ * respTN m r l θ := by rw [respN_add hm]; positivity
  have hcont : Tendsto (fun h ↦ (u + h * (l * cos θ * ω ^ 2)) *
      (respN m r l θ + μ * respTN m r l θ) - (respT m r l θ * μ + respTN m r l θ) *
        (0 - h * (g - l * sin θ * ω ^ 2))) (𝓝[>] 0)
      (𝓝 (u * (respN m r l θ + μ * respTN m r l θ))) := by
    have : ContinuousAt (fun h ↦ (u + h * (l * cos θ * ω ^ 2)) *
      (respN m r l θ + μ * respTN m r l θ) - (respT m r l θ * μ + respTN m r l θ) *
        (0 - h * (g - l * sin θ * ω ^ 2))) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [H, hcont.eventually_lt_const (mul_neg_of_neg_of_pos hu hp),
    self_mem_nhdsWithin] with h h1 h2 h3
  have hv : 0 - h * (g - l * sin θ * ω ^ 2) < 0 := by
    linarith [mul_pos (mem_Ioi.1 h3) (sub_pos.2 hg)]
  have K := h1.contactStep hm hr
  have hu' := K.neg_of (resp_sq_lt hm hr) hμ₀ hv hp h2
  refine ⟨hu', ?_⟩
  have h4 := (K.of_neg hv hu').2.2
  rw [respN_add hm] at h4
  have hb' := hb.ne'
  field_simp at h4 ⊢
  linear_combination h4

end LeanPainleve
