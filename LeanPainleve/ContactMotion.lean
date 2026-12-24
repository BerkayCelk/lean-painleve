import LeanPainleve.Jump
import LeanPainleve.Analysis

/-!
# Motions of the body in time, with sliding, sticking and lift-off

A motion from the time `0` on, under the unilateral constraint and Coulomb's law. It may slide in
both directions, stick, or leave the floor. The file contains the algebra of the two contact modes:
sliding with a fixed ratio `τ = F / N`, and sticking.
-/

namespace LeanPainleve

open Real Set Filter Topology

/-- A motion of the body on the time interval `[0, T)`. `θ` is the angle, `ω` the angular velocity,
`(u, v)` the velocity of the contact point, `y` its height, and `N`, `F` the contact force. The
derivatives at time `0` are one-sided. -/
structure ContactMotion (m r l g μ : ℝ) (θ ω u v y N F : ℝ → ℝ) (T : ℝ) : Prop where
  /-- `ω` is the angular velocity. -/
  angle : ∀ t ∈ Ico 0 T, HasDerivWithinAt θ (ω t) (Ici 0) t
  /-- `v` is the vertical velocity of the contact point. -/
  height : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (v t) (Ici 0) t
  /-- Newton-Euler equations. -/
  dynamics : ∀ t ∈ Ico 0 T, ∃ a aₙ α, HasDerivWithinAt u a (Ici 0) t ∧
    HasDerivWithinAt v aₙ (Ici 0) t ∧ HasDerivWithinAt ω α (Ici 0) t ∧
    m * (a - l * cos (θ t) * ω t ^ 2 - l * sin (θ t) * α) = F t ∧
    m * (aₙ + l * cos (θ t) * α - l * sin (θ t) * ω t ^ 2) = N t - m * g ∧
    m * r ^ 2 * α = l * (F t * sin (θ t) - N t * cos (θ t))
  /-- The contact point does not enter the floor. -/
  height_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ y t
  /-- The floor does not pull. -/
  normal_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ N t
  /-- The floor acts only on contact. -/
  complementarity : ∀ t ∈ Ico 0 T, N t * y t = 0
  /-- Coulomb's law: bound for the friction force. -/
  cone : ∀ t ∈ Ico 0 T, |F t| ≤ μ * N t
  /-- Coulomb's law for sliding in the negative direction. -/
  slides_left : ∀ t ∈ Ico 0 T, u t < 0 → F t = μ * N t
  /-- Coulomb's law for sliding in the positive direction. -/
  slides_right : ∀ t ∈ Ico 0 T, 0 < u t → F t = -(μ * N t)

variable {m r l g μ τ : ℝ}

/-- `D`: the acceleration with which gravity presses the contact point onto the floor. -/
noncomputable def press (l g θ ω : ℝ) : ℝ := g - l * sin θ * ω ^ 2

/-- Normal force per mass while the contact point slides with `F = τ * N`. -/
noncomputable def slipForce (r l g τ θ ω : ℝ) : ℝ := press l g θ ω / contactCoeff r l τ θ

/-- Angular acceleration while the contact point slides with `F = τ * N`. -/
noncomputable def slipAngAcc (r l g τ θ ω : ℝ) : ℝ :=
  l / r ^ 2 * slipForce r l g τ θ ω * (τ * sin θ - cos θ)

/-- Tangential acceleration of the contact point while it slides, times `contactCoeff r l τ θ`. -/
noncomputable def slipAcc (r l g τ θ ω : ℝ) : ℝ :=
  contactCoeff r l τ θ * (l * cos θ * ω ^ 2) +
    press l g θ ω * (l ^ 2 / r ^ 2 * sin θ * (τ * sin θ - cos θ) + τ)

/-- Angular acceleration while the contact point sticks: the body is a pendulum. -/
noncomputable def stickAngAcc (r l g θ : ℝ) : ℝ := -(g * l * cos θ) / (r ^ 2 + l ^ 2)

/-- Normal force per mass while the contact point sticks. -/
noncomputable def stickNormal (r l g θ ω : ℝ) : ℝ :=
  press l g θ ω + l * cos θ * stickAngAcc r l g θ

/-- Friction force per mass while the contact point sticks. -/
noncomputable def stickFriction (r l g θ ω : ℝ) : ℝ :=
  -(l * cos θ * ω ^ 2) - l * sin θ * stickAngAcc r l g θ

/-- The acceleration in the sliding mode has the sign of the excess of the friction force that
sticking would need. -/
theorem slipAcc_eq (hr : 0 < r) (θ ω : ℝ) :
    slipAcc r l g τ θ ω =
      (1 + l ^ 2 / r ^ 2) * (τ * stickNormal r l g θ ω - stickFriction r l g θ ω) := by
  have h : 0 < r ^ 2 + l ^ 2 := by positivity
  rw [slipAcc, stickNormal, stickFriction, stickAngAcc, press, contactCoeff]
  field_simp
  have hs : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  ring_nf
  simp only [hs, show sin θ ^ 3 = sin θ * (1 - cos θ ^ 2) by rw [← hs]; ring]
  ring

/-- Difference of the angular accelerations in the sliding and in the sticking mode. -/
theorem slipAngAcc_sub (hr : 0 < r) {θ : ℝ} (hb : contactCoeff r l τ θ ≠ 0) (ω : ℝ) :
    slipAngAcc r l g τ θ ω - stickAngAcc r l g θ =
      l * sin θ / ((r ^ 2 + l ^ 2) * contactCoeff r l τ θ) * slipAcc r l g τ θ ω := by
  have h : 0 < r ^ 2 + l ^ 2 := by positivity
  have hb' : contactCoeff r l τ θ * r ^ 2 = r ^ 2 + l ^ 2 * (cos θ * (cos θ - τ * sin θ)) := by
    rw [contactCoeff]; field_simp
  rw [slipAngAcc, slipForce, stickAngAcc, slipAcc]
  have key : l * press l g θ ω * (τ * sin θ - cos θ) * (r ^ 2 + l ^ 2) +
      g * l * cos θ * (contactCoeff r l τ θ * r ^ 2) =
      l * sin θ * (contactCoeff r l τ θ * r ^ 2 * (l * cos θ * ω ^ 2) +
        press l g θ ω * (l ^ 2 * sin θ * (τ * sin θ - cos θ) + τ * r ^ 2)) := by
    rw [hb', press]
    linear_combination (l * (g - l * sin θ * ω ^ 2) * (τ * sin θ - cos θ) * l ^ 2) *
      (sin_sq_add_cos_sq θ).symm
  generalize contactCoeff r l τ θ = b at hb key ⊢
  field_simp
  linear_combination key

/-- Local solutions of an autonomous equation of second order. -/
theorem exists_planar {f : ℝ × ℝ → ℝ} {θ₀ ω₀ : ℝ} (hf : ContDiffAt ℝ 1 f (θ₀, ω₀)) :
    ∃ θ ω : ℝ → ℝ, θ 0 = θ₀ ∧ ω 0 = ω₀ ∧
      ∀ᶠ t in 𝓝 0, HasDerivAt θ (ω t) t ∧ HasDerivAt ω (f (θ t, ω t)) t := by
  have hF : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ (p.2, f p)) (θ₀, ω₀) := contDiffAt_snd.prodMk hf
  obtain ⟨α, h0, ε, hε, H⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨fun t ↦ (α t).1, fun t ↦ (α t).2, by simp [h0], by simp [h0], ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : 0 - ε < 0) (by linarith : 0 < 0 + ε)] with t ht
  exact ⟨(H t ht).fst, (H t ht).snd⟩

/-- A contact mode that holds for a short time is a motion with the contact point on the floor. -/
theorem contactMotion_of_mode (hm : 0 < m) {θ ω u α a n f : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝[≥] 0, HasDerivAt θ (ω t) t ∧ HasDerivAt ω (α t) t ∧ HasDerivAt u (a t) t ∧
      a t - l * cos (θ t) * ω t ^ 2 - l * sin (θ t) * α t = f t ∧
      l * cos (θ t) * α t - l * sin (θ t) * ω t ^ 2 = n t - g ∧
      r ^ 2 * α t = l * (f t * sin (θ t) - n t * cos (θ t)) ∧
      0 ≤ n t ∧ |f t| ≤ μ * n t ∧ (u t < 0 → f t = μ * n t) ∧ (0 < u t → f t = -(μ * n t))) :
    ∃ T > 0, ContactMotion m r l g μ θ ω u (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ m * n t)
      (fun t ↦ m * f t) T := by
  obtain ⟨T, hT, H⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h
  refine ⟨T, hT, fun t ht ↦ (H ht).1.hasDerivWithinAt, fun t _ ↦ hasDerivWithinAt_const _ _ _,
    fun t ht ↦ ?_, fun _ _ ↦ le_rfl, fun t ht ↦ ?_, fun t _ ↦ by simp, fun t ht ↦ ?_,
    fun t ht hu ↦ ?_, fun t ht hu ↦ ?_⟩ <;>
    obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := H ht
  · refine ⟨a t, 0, α t, h3.hasDerivWithinAt, hasDerivWithinAt_const _ _ _, h2.hasDerivWithinAt,
      by rw [h4], ?_, ?_⟩
    · linear_combination m * h5
    · linear_combination m * h6
  · positivity
  · rw [abs_mul, abs_of_pos hm]
    linarith [mul_le_mul_of_nonneg_left h8 hm.le]
  · rw [h9 hu]; ring
  · rw [h10 hu]; ring

theorem continuous_contactCoeff (r l τ : ℝ) : Continuous (contactCoeff r l τ) := by
  unfold contactCoeff
  fun_prop

/-- The sliding mode with ratio `τ`, for a short time around `0`. -/
def SlipSolution (r l g τ : ℝ) (θ ω u : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 0, HasDerivAt θ (ω t) t ∧ HasDerivAt ω (slipAngAcc r l g τ (θ t) (ω t)) t ∧
    HasDerivAt u (slipAcc r l g τ (θ t) (ω t) / contactCoeff r l τ (θ t)) t ∧
    0 < contactCoeff r l τ (θ t)

/-- The sticking mode, for a short time around `0`. -/
def StickSolution (r l g : ℝ) (θ ω : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 0, HasDerivAt θ (ω t) t ∧ HasDerivAt ω (stickAngAcc r l g (θ t)) t

theorem exists_slipSolution {θ₀ : ℝ} (hb : 0 < contactCoeff r l τ θ₀) (ω₀ u₀ : ℝ) :
    ∃ θ ω u, θ 0 = θ₀ ∧ ω 0 = ω₀ ∧ u 0 = u₀ ∧ SlipSolution r l g τ θ ω u := by
  have hf : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ slipAngAcc r l g τ p.1 p.2) (θ₀, ω₀) := by
    unfold slipAngAcc slipForce press
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ contactCoeff r l τ p.1) (θ₀, ω₀) := by
      unfold contactCoeff
      fun_prop
    have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ (g - l * sin p.1 * p.2 ^ 2) /
        contactCoeff r l τ p.1) (θ₀, ω₀) :=
      ContDiffAt.div (by fun_prop) h1 hb.ne'
    fun_prop
  obtain ⟨θ, ω, h1, h2, h3⟩ := exists_planar hf
  have hb' : ∀ᶠ t in 𝓝 0, 0 < contactCoeff r l τ (θ t) := by
    have hc : ContinuousAt (fun t ↦ contactCoeff r l τ (θ t)) 0 :=
      (continuous_contactCoeff r l τ).continuousAt.comp h3.self_of_nhds.1.continuousAt
    exact hc.tendsto.eventually_const_lt (by rwa [h1])
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and hb')
  have H' (t) (ht : t ∈ Ioo (-ε) ε) := H t (by simpa [Real.ball_eq_Ioo] using ht)
  have hcont : ContinuousOn (fun t ↦ slipAcc r l g τ (θ t) (ω t) / contactCoeff r l τ (θ t))
      (Ioo (-ε) ε) := by
    intro t ht
    have h4 := (H' t ht).1.1.continuousAt
    have h5 := (H' t ht).1.2.continuousAt
    have h6 : ContinuousAt (fun t ↦ contactCoeff r l τ (θ t)) t :=
      (continuous_contactCoeff r l τ).continuousAt.comp h4
    refine (ContinuousAt.div ?_ h6 (H' t ht).2.ne').continuousWithinAt
    unfold slipAcc press
    fun_prop
  obtain ⟨P, hP⟩ := exists_primitive (by linarith : -ε < ε) hcont
  refine ⟨θ, ω, fun t ↦ u₀ + (P t - P 0), h1, h2, by simp, ?_⟩
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with t ht
  exact ⟨(H' t ht).1.1, (H' t ht).1.2, ((hP t ht).sub_const _).const_add _, (H' t ht).2⟩

theorem exists_stickSolution (hr : 0 < r) (θ₀ ω₀ : ℝ) :
    ∃ θ ω, θ 0 = θ₀ ∧ ω 0 = ω₀ ∧ StickSolution r l g θ ω := by
  have h : r ^ 2 + l ^ 2 ≠ 0 := by positivity
  have hf : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ stickAngAcc r l g p.1) (θ₀, ω₀) := by
    unfold stickAngAcc
    fun_prop (disch := assumption)
  exact exists_planar hf

/-- The sliding mode is a motion while the floor pushes and friction opposes the sliding. -/
theorem SlipSolution.exists_motion {θ ω u : ℝ → ℝ} (H : SlipSolution r l g τ θ ω u) (hm : 0 < m)
    (hr : 0 < r) (hτ : |τ| ≤ μ) (hD : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ press l g (θ t) (ω t))
    (hu : ∀ᶠ t in 𝓝[≥] 0, (u t < 0 → τ = μ) ∧ (0 < u t → τ = -μ)) :
    ∃ v y N F, ∃ T > 0, v 0 = 0 ∧ y 0 = 0 ∧ ContactMotion m r l g μ θ ω u v y N F T := by
  obtain ⟨T, hT, h⟩ := contactMotion_of_mode (m := m) (r := r) (l := l) (g := g) (μ := μ) hm
    (θ := θ) (ω := ω) (u := u) (α := fun t ↦ slipAngAcc r l g τ (θ t) (ω t))
    (a := fun t ↦ slipAcc r l g τ (θ t) (ω t) / contactCoeff r l τ (θ t))
    (n := fun t ↦ slipForce r l g τ (θ t) (ω t))
    (f := fun t ↦ τ * slipForce r l g τ (θ t) (ω t)) (by
      filter_upwards [nhdsWithin_le_nhds H, hD, hu] with t h1 h2 h3
      obtain ⟨h4, h5, h6, h7⟩ := h1
      have hn : 0 ≤ slipForce r l g τ (θ t) (ω t) := div_nonneg h2 h7.le
      have h8 : slipForce r l g τ (θ t) (ω t) * contactCoeff r l τ (θ t) =
          press l g (θ t) (ω t) := div_mul_cancel₀ _ h7.ne'
      refine ⟨h4, h5, h6, ?_, ?_, ?_, hn, ?_, fun h ↦ by rw [h3.1 h], fun h ↦ by rw [h3.2 h]; ring⟩
      · rw [slipAcc, ← h8, slipAngAcc]
        have := h7.ne'
        field_simp
        ring
      · rw [slipAngAcc]
        rw [press, contactCoeff] at h8
        linear_combination -h8
      · rw [slipAngAcc]
        field_simp
      · rw [abs_mul, abs_of_nonneg hn]
        gcongr)
  exact ⟨_, _, _, _, T, hT, rfl, rfl, h⟩

/-- The sticking mode is a motion while its contact force lies in the friction cone. -/
theorem StickSolution.exists_motion {θ ω : ℝ → ℝ} (H : StickSolution r l g θ ω) (hm : 0 < m)
    (hr : 0 < r) (hn : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ stickNormal r l g (θ t) (ω t))
    (hf : ∀ᶠ t in 𝓝[≥] 0, |stickFriction r l g (θ t) (ω t)| ≤ μ * stickNormal r l g (θ t) (ω t)) :
    ∃ v y N F, ∃ T > 0, v 0 = 0 ∧ y 0 = 0 ∧
      ContactMotion m r l g μ θ ω (fun _ ↦ 0) v y N F T := by
  have hJ : 0 < r ^ 2 + l ^ 2 := by positivity
  obtain ⟨T, hT, h⟩ := contactMotion_of_mode (m := m) (r := r) (l := l) (g := g) (μ := μ) hm
    (θ := θ) (ω := ω) (u := fun _ ↦ 0) (α := fun t ↦ stickAngAcc r l g (θ t)) (a := fun _ ↦ 0)
    (n := fun t ↦ stickNormal r l g (θ t) (ω t))
    (f := fun t ↦ stickFriction r l g (θ t) (ω t)) (by
      filter_upwards [nhdsWithin_le_nhds H, hn, hf] with t h1 h2 h3
      refine ⟨h1.1, h1.2, hasDerivAt_const _ _, ?_, ?_, ?_, h2, h3, by simp, by simp⟩
      · rw [stickFriction]; ring
      · rw [stickNormal, press]; ring
      · have h4 : stickAngAcc r l g (θ t) * (r ^ 2 + l ^ 2) = -(g * l * cos (θ t)) :=
          div_mul_cancel₀ _ hJ.ne'
        rw [stickNormal, stickFriction, press]
        linear_combination h4 + l ^ 2 * stickAngAcc r l g (θ t) * sin_sq_add_cos_sq (θ t))
  exact ⟨_, _, _, _, T, hT, rfl, rfl, h⟩

end LeanPainleve
