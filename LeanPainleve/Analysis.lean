import Mathlib

/-!
# Auxiliary analysis

Primitives, linear differential equations and inverse functions on open intervals.
-/

namespace LeanPainleve

open Real Set Filter Topology

variable {a b : ℝ}

theorem exists_primitive {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Ioo a b)) :
    ∃ F : ℝ → ℝ, ∀ x ∈ Ioo a b, HasDerivAt F (f x) x := by
  obtain ⟨c, hc⟩ := nonempty_Ioo.2 hab
  refine ⟨fun x ↦ ∫ y in c..x, f y, fun x hx ↦ ?_⟩
  have hsub : uIcc c x ⊆ Ioo a b := (ordConnected_Ioo).uIcc_subset hc hx
  exact intervalIntegral.integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hf.continuousAt (Ioo_mem_nhds hx.1 hx.2))

theorem continuousOn_of_hasDerivAt {F f : ℝ → ℝ} (h : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) :
    ContinuousOn F (Ioo a b) :=
  fun x hx ↦ (h x hx).continuousAt.continuousWithinAt

/-- A linear differential equation has a solution on the whole interval. -/
theorem exists_linear_ode {p f : ℝ → ℝ} (hp : ContinuousOn p (Ioo a b))
    (hf : ContinuousOn f (Ioo a b)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (u₀ : ℝ) :
    ∃ u : ℝ → ℝ, u x₀ = u₀ ∧ ∀ x ∈ Ioo a b, HasDerivAt u (p x * u x + f x) x := by
  have hab := hx₀.1.trans hx₀.2
  obtain ⟨P, hP⟩ := exists_primitive hab hp
  have hPc := continuousOn_of_hasDerivAt hP
  obtain ⟨G, hG⟩ := exists_primitive hab (f := fun x ↦ exp (-P x) * f x)
    ((continuous_exp.comp_continuousOn hPc.neg).mul hf)
  refine ⟨fun x ↦ exp (P x) * (exp (-P x₀) * u₀ + (G x - G x₀)), ?_, fun x hx ↦ ?_⟩
  · simp [← mul_assoc, ← exp_add]
  · refine ((hP x hx).exp.mul (((hG x hx).sub_const _).const_add _)).congr_deriv ?_
    have : exp (P x) * exp (-P x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination f x * this

/-- Comparison: `w' ≥ p w` and `w x₀ ≥ 0` imply `w ≥ 0` to the right of `x₀`. -/
theorem nonneg_of_linear_ineq {p w w' : ℝ → ℝ} (hp : ContinuousOn p (Ioo a b)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hw : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hle : ∀ x ∈ Ioo a b, p x * w x ≤ w' x) (h0 : 0 ≤ w x₀) :
    ∀ x ∈ Ico x₀ b, 0 ≤ w x := by
  obtain ⟨P, hP⟩ := exists_primitive (hx₀.1.trans hx₀.2) hp
  have hd (x) (hx : x ∈ Ioo a b) : HasDerivAt (fun x ↦ exp (-P x) * w x)
      (exp (-P x) * (w' x - p x * w x)) x :=
    ((hP x hx).neg.exp.mul (hw x hx)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hmono : MonotoneOn (fun x ↦ exp (-P x) * w x) (Ioo a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b) (continuousOn_of_hasDerivAt hd)
      (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> rw [interior_Ioo] at hx
    · exact (hd x hx).differentiableAt.differentiableWithinAt
    · rw [(hd x hx).deriv]
      exact mul_nonneg (exp_pos _).le (sub_nonneg.2 (hle x hx))
  intro x hx
  have h1 := hmono hx₀ ⟨hx₀.1.trans_le hx.1, hx.2⟩ hx.1
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (exp_pos _).le h0).trans h1) (exp_pos _)

/-- A function whose derivative is at least `c / (b - x)` tends to infinity at `b`. -/
theorem tendsto_atTop_of_le_deriv {f f' : ℝ → ℝ} {c : ℝ} (hab : a < b) (hc : 0 < c)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hle : ∀ x ∈ Ioo a b, c / (b - x) ≤ f' x) :
    Tendsto f (𝓝[<] b) atTop := by
  have hd (x) (hx : x ∈ Ioo a b) : HasDerivAt (fun x ↦ f x + c * log (b - x))
      (f' x + c * (-1 / (b - x))) x :=
    (hf x hx).add ((((hasDerivAt_id' x).const_sub b).log (sub_pos.2 hx.2).ne').const_mul c)
  have hmono : MonotoneOn (fun x ↦ f x + c * log (b - x)) (Ioo a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b) (continuousOn_of_hasDerivAt hd)
      (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> rw [interior_Ioo] at hx
    · exact (hd x hx).differentiableAt.differentiableWithinAt
    · rw [(hd x hx).deriv]
      have := hle x hx
      have e : c * (-1 / (b - x)) = -(c / (b - x)) := by ring
      linarith
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 hab
  have h0 : Tendsto (fun x ↦ b - x) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x ↦ b - x) (𝓝 b) (𝓝 (b - b)) :=
        (continuous_const.sub continuous_id).tendsto b
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.2 (mem_Iio.1 hx)
  have hlog : Tendsto (fun x ↦ f y + c * log (b - y) + -c * log (b - x)) (𝓝[<] b) atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_log_nhdsGT_zero.comp h0).const_mul_atBot_of_neg (neg_neg_of_pos hc))
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsLT hy.2] with x hx
  have := hmono hy ⟨hy.1.trans hx.1, hx.2⟩ hx.1.le
  simp only at this
  linarith

/-- A bounded function with positive derivative on `(a, b)` has an inverse near the right end. -/
theorem exists_inverse {τ τ' : ℝ → ℝ} (hd : ∀ x ∈ Ioo a b, HasDerivAt τ (τ' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < τ' x) {M : ℝ} (hM : ∀ x ∈ Ioo a b, τ x ≤ M) {c : ℝ}
    (hc : c ∈ Ioo a b) :
    ∃ (T : ℝ) (φ : ℝ → ℝ), τ c < T ∧ (∀ t ∈ Ioo (τ c) T, φ t ∈ Ioo c b) ∧
      (∀ t ∈ Ioo (τ c) T, HasDerivAt φ (τ' (φ t))⁻¹ t) ∧ Tendsto φ (𝓝[<] T) (𝓝 b) := by
  have hsub : Ico c b ⊆ Ioo a b := fun x hx ↦ ⟨hc.1.trans_le hx.1, hx.2⟩
  have hsub' : Ioo c b ⊆ Ioo a b := Ioo_subset_Ico_self.trans hsub
  have hcont := continuousOn_of_hasDerivAt hd
  have hmono : StrictMonoOn τ (Ioo a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hcont fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    exact hpos x hx
  have hbdd : BddAbove (τ '' Ioo c b) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x (hsub' hx)⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sSup (τ '' Ioo c b) := ⟨_, rfl⟩
  have hlt (x) (hx : x ∈ Ico c b) : τ x < T := by
    obtain ⟨y, hy⟩ := nonempty_Ioo.2 hx.2
    have hy' : y ∈ Ioo c b := ⟨hx.1.trans_lt hy.1, hy.2⟩
    exact (hmono (hsub hx) (hsub' hy') hy.1).trans_le (hT ▸ le_csSup hbdd ⟨y, hy', rfl⟩)
  have hsurj (t) (ht : t ∈ Ioo (τ c) T) : ∃ x ∈ Ioo c b, τ x = t := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hty⟩ := exists_lt_of_lt_csSup
      ((nonempty_Ioo.2 hc.2).image τ) (hT ▸ ht.2)
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Ioo hy.1.le
      (hcont.mono fun z hz ↦ hsub ⟨hz.1, hz.2.trans_lt hy.2⟩) ⟨ht.1, hty⟩
    exact ⟨x, ⟨hx.1, hx.2.trans hy.2⟩, hxt⟩
  choose! φ hφ hτφ using hsurj
  have hφτ (x) (hx : x ∈ Ioo c b) : τ x ∈ Ioo (τ c) T ∧ φ (τ x) = x := by
    have h1 : τ x ∈ Ioo (τ c) T := ⟨hmono hc (hsub' hx) hx.1, hlt x ⟨hx.1.le, hx.2⟩⟩
    exact ⟨h1, hmono.injOn (hsub' (hφ _ h1)) (hsub' hx) (hτφ _ h1)⟩
  have hφmono : StrictMonoOn φ (Ioo (τ c) T) := fun t ht t' ht' htt' ↦ by
    rw [← hmono.lt_iff_lt (hsub' (hφ t ht)) (hsub' (hφ t' ht')), hτφ t ht, hτφ t' ht']
    exact htt'
  refine ⟨T, φ, hlt c ⟨le_rfl, hc.2⟩, hφ, fun t ht ↦ ?_, ?_⟩
  · have himg : φ '' Ioo (τ c) T ∈ 𝓝 (φ t) :=
      mem_of_superset (Ioo_mem_nhds (hφ t ht).1 (hφ t ht).2)
        fun x hx ↦ ⟨τ x, (hφτ x hx).1, (hφτ x hx).2⟩
    have hnhds := Ioo_mem_nhds ht.1 ht.2
    refine HasDerivAt.of_local_left_inverse
      (hφmono.continuousAt_of_image_mem_nhds hnhds himg) (hd _ (hsub' (hφ t ht)))
      (hpos _ (hsub' (hφ t ht))).ne' ?_
    filter_upwards [hnhds] with u hu using hτφ u hu
  · refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨x, hx⟩ := nonempty_Ioo.2 (max_lt hy hc.2)
      have hx' : x ∈ Ioo c b := ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩
      filter_upwards [Ioo_mem_nhdsLT (hφτ x hx').1.2] with t ht
      have h1 := hφmono (hφτ x hx').1 ⟨(hφτ x hx').1.1.trans ht.1, ht.2⟩ ht.1
      rw [(hφτ x hx').2] at h1
      exact (le_max_left _ _).trans_lt (hx.1.trans h1)
    · filter_upwards [Ioo_mem_nhdsLT (hlt c ⟨le_rfl, hc.2⟩)] with t ht
      exact (hφ t ht).2.trans hy

end LeanPainleve
