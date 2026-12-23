import LeanPainleve.Motion

/-!
# Sliding motions do not reach the threshold for `μ ≤ μCrit`

Along a sliding motion the normal force satisfies a differential equation that is singular where
`contactCoeff` vanishes (`SlidingMotion.hasDerivAt_force`). Its form shows that a motion approaching
the threshold would need a negative normal force or an infinite velocity.
-/

namespace LeanPainleve

open Real Set Filter Topology

variable {m r l g μ : ℝ} {θ ω v N : ℝ → ℝ} {t₀ s T t θs : ℝ}

/-- A nonnegative function cannot decrease as fast as the logarithm of a function tending to `0`. -/
theorem false_of_deriv_le_log {G G' δ δ' : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hsT : s < T)
    (hG : ∀ t ∈ Ioo s T, HasDerivAt G (G' t) t) (hδ : ∀ t ∈ Ioo s T, HasDerivAt δ (δ' t) t)
    (hG₀ : ∀ t ∈ Ioo s T, 0 ≤ G t) (hδ₀ : ∀ t ∈ Ioo s T, 0 < δ t)
    (hle : ∀ t ∈ Ioo s T, G' t ≤ c * (δ' t / δ t)) (hT : Tendsto δ (𝓝[<] T) (𝓝 0)) : False := by
  have hd (t) (ht : t ∈ Ioo s T) :
      HasDerivAt (fun t ↦ c * log (δ t) - G t) (c * (δ' t / δ t) - G' t) t :=
    (((hδ t ht).log (hδ₀ t ht).ne').const_mul c).sub (hG t ht)
  have hmono : MonotoneOn (fun t ↦ c * log (δ t) - G t) (Ioo s T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo s T)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Ioo] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at ht
      rw [(hd t ht).deriv]
      linarith [hle t ht]
  obtain ⟨u, hu⟩ := nonempty_Ioo.2 hsT
  have hδT : Tendsto δ (𝓝[<] T) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hT, by filter_upwards [Ioo_mem_nhdsLT hsT] using hδ₀⟩
  have hlog := (tendsto_log_nhdsGT_zero.comp hδT).const_mul_atBot hc
  obtain ⟨t, ht, htu⟩ := ((hlog.eventually_lt_atBot (c * log (δ u) - G u)).and
    (Ioo_mem_nhdsLT hu.2)).exists
  have h1 := hmono hu ⟨hu.1.trans htu.1, htu.2⟩ htu.1.le
  have h2 := hG₀ t ⟨hu.1.trans htu.1, htu.2⟩
  simp only [Function.comp_apply] at ht h1
  linarith

/-- The coefficient of the normal force in the singular term of its differential equation. -/
theorem bracket_div_eq (hr : 0 < r) {x : ℝ} (hs : 0 < sin x) (hc : 0 < cos x) :
    (3 * sin x ^ 2 - (1 + l ^ 2 / r ^ 2) * cos x ^ 2) / (sin x * cos x) =
      2 * l * spin r l μ x * sin x +
      l ^ 2 / r ^ 2 * (-sin x * (cos x - μ * sin x) + cos x * (-sin x - μ * cos x)) +
      contactCoeff r l μ x * ((3 * sin x ^ 2 - cos x ^ 2) / (sin x * cos x)) := by
  rw [contactCoeff, spin]
  field_simp
  linear_combination (l ^ 2 * cos x ^ 2) * sin_sq_add_cos_sq x

/-- The differential equation of the normal force. The first term is singular where `contactCoeff`
vanishes; the sign of `3 sin² θ - (1 + l² / r²) cos² θ` decides what happens there. -/
theorem SlidingMotion.hasDerivAt_force (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m)
    (hr : 0 < r)
    (ht : t ∈ Ioo t₀ T) (hb : contactCoeff r l μ (θ t) ≠ 0) :
    HasDerivAt (fun t ↦ N t / m)
      (-(ω t / contactCoeff r l μ (θ t)) * (l * cos (θ t) * ω t ^ 2 + N t / m *
        ((3 * sin (θ t) ^ 2 - (1 + l ^ 2 / r ^ 2) * cos (θ t) ^ 2) / (sin (θ t) * cos (θ t)))) +
        ω t * (N t / m) * ((3 * sin (θ t) ^ 2 - cos (θ t) ^ 2) / (sin (θ t) * cos (θ t)))) t := by
  have hθ := h.angle t ht
  have hB := (hasDerivAt_contactCoeff r l μ (θ t)).comp t hθ
  have hD := (((hθ.sin.const_mul l).mul ((h.hasDerivAt_ω hm hr ht).pow 2))).const_sub g
  have hq : HasDerivAt (fun t ↦ (g - l * sin (θ t) * ω t ^ 2) / contactCoeff r l μ (θ t)) _ t :=
    hD.div hB hb
  have heq : (fun t ↦ N t / m) =ᶠ[𝓝 t]
      fun t ↦ (g - l * sin (θ t) * ω t ^ 2) / contactCoeff r l μ (θ t) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, hB.continuousAt.eventually_ne hb] with u hu hbu
    exact (eq_div_iff hbu).2 (h.force_eq hm hr hu)
  refine (hq.congr_deriv ?_).congr_of_eventuallyEq heq
  have hs := sin_pos_of_acute (h.acute t ht).1 (h.acute t ht).2
  have hc := cos_pos_of_acute (h.acute t ht).1 (h.acute t ht).2
  have hf := h.force_eq hm hr ht
  simp only [Pi.pow_apply, Pi.mul_apply]
  rw [← hf]
  rw [bracket_div_eq hr hs hc]
  field_simp
  ring

/-- First case: if the motion approaches `θs` with `ω / contactCoeff > 0` and the coefficient of `N`
in the singular term is harmless, the normal force falls below zero. The sign `ε` is `1` for an
approach from below and `-1` for one from above. -/
theorem SlidingMotion.false_of_force_falls (h : SlidingMotion m r l g μ θ ω v N s T) (hm : 0 < m)
    (hr : 0 < r)
    (hsT : s < T) {ε c K M₁ M₂ : ℝ} (hε : ε ^ 2 = 1) (hc : 0 < c) (hK : 0 < K) (hM₁ : 0 ≤ M₁)
    (hω : ∀ t ∈ Ioo s T, 0 < ε * ω t)
    (hb : ∀ t ∈ Ioo s T, 0 < ε * contactCoeff r l μ (θ t))
    (hδ : ∀ t ∈ Ioo s T, 0 < ε * (θs - θ t))
    (hbK : ∀ t ∈ Ioo s T, ε * contactCoeff r l μ (θ t) ≤ K * (ε * (θs - θ t)))
    (hcω : ∀ t ∈ Ioo s T, c ≤ l * cos (θ t) * ω t ^ 2)
    (h₁ : ∀ t ∈ Ioo s T, -M₁ ≤ ε * ((3 * sin (θ t) ^ 2 - (1 + l ^ 2 / r ^ 2) * cos (θ t) ^ 2) /
      (sin (θ t) * cos (θ t)) / contactCoeff r l μ (θ t)))
    (h₂ : ∀ t ∈ Ioo s T, |(3 * sin (θ t) ^ 2 - cos (θ t) ^ 2) / (sin (θ t) * cos (θ t))| ≤ M₂)
    (hT : Tendsto θ (𝓝[<] T) (𝓝 θs)) : False := by
  have hδd (t) (ht : t ∈ Ioo s T) : HasDerivAt (fun t ↦ ε * (θs - θ t)) (ε * (-ω t)) t :=
    ((h.angle t ht).const_sub θs).const_mul ε
  have hδT : Tendsto (fun t ↦ ε * (θs - θ t)) (𝓝[<] T) (𝓝 0) := by
    simpa using (hT.const_sub θs).const_mul ε
  have hb₀ (t) (ht : t ∈ Ioo s T) : contactCoeff r l μ (θ t) ≠ 0 := fun h0 ↦ by
    have := hb t ht
    rw [h0, mul_zero] at this
    exact this.false
  refine false_of_deriv_le_log (c := c / K) (by positivity) hsT
    (fun t ht ↦ (h.hasDerivAt_force hm hr ht (hb₀ t ht)).mul
      ((hδd t ht).const_mul (M₁ + M₂)).exp) hδd
    (fun t ht ↦ mul_nonneg (h.normal_nonneg hm ht) (exp_pos _).le) hδ (fun t ht ↦ ?_) hδT
  have hn := h.normal_nonneg hm ht
  have hb₀ := hb₀ t ht
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (h₂ t ht)
  have he : 1 ≤ exp ((M₁ + M₂) * (ε * (θs - θ t))) :=
    one_le_exp (mul_nonneg (by linarith) (hδ t ht).le)
  have hω := hω t ht
  have hb := hb t ht
  have hδ := hδ t ht
  have hbK := hbK t ht
  have hcω := hcω t ht
  have h₁ := h₁ t ht
  have h₂ := (abs_le.1 (h₂ t ht))
  generalize (3 * sin (θ t) ^ 2 - (1 + l ^ 2 / r ^ 2) * cos (θ t) ^ 2) /
    (sin (θ t) * cos (θ t)) = E at h₁ ⊢
  generalize (3 * sin (θ t) ^ 2 - cos (θ t) ^ 2) / (sin (θ t) * cos (θ t)) = X at h₂ ⊢
  generalize l * cos (θ t) * ω t ^ 2 = C at hcω ⊢
  generalize contactCoeff r l μ (θ t) = b at hb hbK h₁ hb₀ ⊢
  generalize exp ((M₁ + M₂) * (ε * (θs - θ t))) = e at he ⊢
  generalize ε * (θs - θ t) = d at hδ hbK ⊢
  generalize N t / m = n at hn ⊢
  generalize ω t = w at hω ⊢
  have hwb : w / b = ε * w / (ε * b) := by
    have : ε ≠ 0 := by rintro rfl; norm_num at hε
    field_simp
  have hX : w * n * X ≤ ε * w * n * M₂ := by
    have h3 : ε * X ≤ M₂ := by
      obtain h4 | h4 := mul_self_eq_one_iff.1 ((sq ε).symm.trans hε) <;> subst h4 <;> linarith
    calc w * n * X = ε * w * n * (ε * X) := by linear_combination (-(w * n * X)) * hε
      _ ≤ ε * w * n * M₂ := by gcongr
  have hE : -(ε * w * n * M₁) ≤ w / b * (n * E) := by
    calc -(ε * w * n * M₁) = ε * w * n * -M₁ := by ring
      _ ≤ ε * w * n * (ε * (E / b)) := by gcongr
      _ = w / b * (n * E) := by
        field_simp
        linear_combination (w * n * E) * hε
  have hC : ε * w / (K * d) * c ≤ w / b * C := by
    rw [hwb]
    gcongr
  have hfin : -(w / b) * (C + n * E) + w * n * X + n * ((M₁ + M₂) * (ε * -w)) ≤
      -(ε * w / (K * d) * c) := by linarith
  calc _ = (-(w / b) * (C + n * E) + w * n * X + n * ((M₁ + M₂) * (ε * -w))) * e := by ring
    _ ≤ -(ε * w / (K * d) * c) * e := by gcongr
    _ ≤ -(ε * w / (K * d) * c) * 1 :=
      mul_le_mul_of_nonpos_left he (neg_nonpos.2 (by positivity))
    _ = c / K * (ε * -w / d) := by field_simp

/-- Second case: if the motion approaches `θs` with `ω / contactCoeff < 0` and bounded velocity, the
normal force grows so fast that the velocity cannot stay bounded. -/
theorem SlidingMotion.false_of_force_rises (h : SlidingMotion m r l g μ θ ω v N s T) (hm : 0 < m)
    (hr : 0 < r)
    (hl : 0 < l) (hsT : s < T) {ε c K W : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hω : ∀ t ∈ Ioo s T, 0 < ε * ω t)
    (hb : ∀ t ∈ Ioo s T, 0 < -(ε * contactCoeff r l μ (θ t)))
    (hδ : ∀ t ∈ Ioo s T, 0 < ε * (θs - θ t))
    (hbK : ∀ t ∈ Ioo s T, -(ε * contactCoeff r l μ (θ t)) ≤ K * (ε * (θs - θ t)))
    (hspin : ∀ t ∈ Ioo s T, c ≤ spin r l μ (θ t))
    (hW : ∀ t ∈ Ioo s T, ε * ω t ≤ W ∧ ω t ≤ W)
    (hT : Tendsto θ (𝓝[<] T) (𝓝 θs)) : False := by
  have hD (t) (ht : t ∈ Ioo s T) :
      HasDerivAt (fun t ↦ -ε * (g - l * sin (θ t) * ω t ^ 2))
        (ε * ω t * (l * cos (θ t) * ω t ^ 2 +
          2 * l * sin (θ t) * (spin r l μ (θ t) * (N t / m)))) t := by
    refine (((((h.angle t ht).sin.const_mul l).mul
      ((h.hasDerivAt_ω hm hr ht).pow 2)).const_sub g).const_mul (-ε)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have hmono : StrictMonoOn (fun t ↦ -ε * (g - l * sin (θ t) * ω t ^ 2)) (Ioo s T) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo s T)
      (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    rw [(hD t ht).deriv]
    have h1 := sin_pos_of_acute (h.acute t ht).1 (h.acute t ht).2
    have h2 := cos_pos_of_acute (h.acute t ht).1 (h.acute t ht).2
    have h3 := h.normal_nonneg hm ht
    have h4 := hc.trans_le (hspin t ht)
    have h5 := hω t ht
    have h6 : ω t ≠ 0 := by rintro h0; rw [h0, mul_zero] at h5; exact h5.false
    positivity
  have hDn (t) (ht : t ∈ Ioo s T) : -ε * (g - l * sin (θ t) * ω t ^ 2) =
      N t / m * -(ε * contactCoeff r l μ (θ t)) := by
    rw [← h.force_eq hm hr ht]; ring
  obtain ⟨u, hu⟩ := nonempty_Ioo.2 hsT
  obtain ⟨u', hu'⟩ := nonempty_Ioo.2 hu.2
  have hu'' : u' ∈ Ioo s T := ⟨hu.1.trans hu'.1, hu'.2⟩
  obtain ⟨d, hd⟩ : ∃ d, d = -ε * (g - l * sin (θ u') * ω u' ^ 2) := ⟨_, rfl⟩
  have hd₀ : 0 < d := by
    have h1 := hmono hu hu'' hu'.1
    have h2 := mul_nonneg (h.normal_nonneg hm hu) (hb u hu).le
    rw [← hDn u hu] at h2
    exact hd ▸ h2.trans_lt h1
  have hsub : Ioo u' T ⊆ Ioo s T := Ioo_subset_Ioo_left hu''.1.le
  have hW₀ : 0 < W := (hω u hu).trans_le (hW u hu).1
  refine false_of_deriv_le_log (G := fun t ↦ W - ω t) (c := c * d / (K * W)) (by positivity) hu'.2
    (fun t ht ↦ (h.hasDerivAt_ω hm hr (hsub ht)).const_sub W)
    (fun t ht ↦ ((h.angle t (hsub ht)).const_sub θs).const_mul ε)
    (fun t ht ↦ sub_nonneg.2 (hW t (hsub ht)).2) (fun t ht ↦ hδ t (hsub ht)) (fun t ht ↦ ?_)
    (by simpa using (hT.const_sub θs).const_mul ε)
  have ht' := hsub ht
  have h1 : d ≤ N t / m * (K * (ε * (θs - θ t))) := by
    rw [hd]
    refine (hmono hu'' ht' ht.1).le.trans ?_
    simp only [hDn t ht']
    exact mul_le_mul_of_nonneg_left (hbK t ht') (h.normal_nonneg hm ht')
  have h2 := hδ t ht'
  have h3 := hspin t ht'
  have h4 := (hW t ht').1
  have h5 := h.normal_nonneg hm ht'
  have h6 := hω t ht'
  generalize ε * (θs - θ t) = δ at h1 h2 ⊢
  have h7 : d / (K * δ) ≤ N t / m := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h8 : c * d / (K * W) * (ε * ω t / δ) ≤ spin r l μ (θ t) * (N t / m) := by
    calc c * d / (K * W) * (ε * ω t / δ) = c * (d / (K * δ)) * (ε * ω t / W) := by field_simp
      _ ≤ c * (d / (K * δ)) * 1 := by
        gcongr
        exact (div_le_one hW₀).2 h4
      _ ≤ spin r l μ (θ t) * (N t / m) := by
        rw [mul_one]
        exact mul_le_mul h3 h7 (by positivity) (hc.le.trans h3)
  have h9 : ε * -ω t / δ = -(ε * ω t / δ) := by ring
  rw [h9]
  linarith

theorem SlidingMotion.monotoneOn_ω (h : SlidingMotion m r l g μ θ ω v N s T) (hm : 0 < m)
    (hr : 0 < r)
    (hspin : ∀ t ∈ Ioo s T, 0 ≤ spin r l μ (θ t)) : MonotoneOn ω (Ioo s T) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo s T)
    (fun t ht ↦ (h.hasDerivAt_ω hm hr ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
    fun t ht ↦ ?_ <;> rw [interior_Ioo] at ht
  · exact (h.hasDerivAt_ω hm hr ht).differentiableAt.differentiableWithinAt
  · rw [(h.hasDerivAt_ω hm hr ht).deriv]
    exact mul_nonneg (hspin t ht) (h.normal_nonneg hm ht)

/-- A motion that approaches `θs` from below has positive angular velocity at some instant. -/
theorem SlidingMotion.exists_ω_pos (h : SlidingMotion m r l g μ θ ω v N s T) (hsT : s < T)
    (hlt : ∀ t ∈ Ioo s T, θ t < θs) (hT : Tendsto θ (𝓝[<] T) (𝓝 θs)) :
    ∃ t ∈ Ioo s T, 0 < ω t := by
  obtain ⟨u, hu⟩ := nonempty_Ioo.2 hsT
  obtain ⟨u', hu', huu'⟩ := ((hT.eventually_const_lt (hlt u hu)).and (Ioo_mem_nhdsLT hu.2)).exists
  have hsub : Icc u u' ⊆ Ioo s T := fun t ht ↦ ⟨hu.1.trans_le ht.1, ht.2.trans_lt huu'.2⟩
  obtain ⟨t, ht, hωt⟩ := exists_hasDerivAt_eq_slope θ ω huu'.1
    (fun t ht ↦ (h.angle t (hsub ht)).continuousAt.continuousWithinAt)
    fun t ht ↦ h.angle t (hsub (Ioo_subset_Icc_self ht))
  exact ⟨t, hsub (Ioo_subset_Icc_self ht), hωt ▸ div_pos (sub_pos.2 hu') (sub_pos.2 huu'.1)⟩

/-- A motion that approaches `θs` from above has negative angular velocity. -/
theorem SlidingMotion.ω_neg (h : SlidingMotion m r l g μ θ ω v N s T) (hm : 0 < m) (hr : 0 < r)
    (hspin : ∀ t ∈ Ioo s T, 0 ≤ spin r l μ (θ t)) (hlt : ∀ t ∈ Ioo s T, θs < θ t)
    (hT : Tendsto θ (𝓝[<] T) (𝓝 θs)) : ∀ t ∈ Ioo s T, ω t < 0 := by
  intro t ht
  by_contra hcon
  push Not at hcon
  have hsub : Ico t T ⊆ Ioo s T := fun u hu ↦ ⟨ht.1.trans_le hu.1, hu.2⟩
  have hmono : MonotoneOn θ (Ico t T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico t T)
      (fun u hu ↦ (h.angle u (hsub hu)).continuousAt.continuousWithinAt) (fun u hu ↦ ?_)
      fun u hu ↦ ?_ <;> rw [interior_Ico] at hu
    · exact (h.angle u (hsub (Ioo_subset_Ico_self hu))).differentiableAt.differentiableWithinAt
    · have hu' := hsub (Ioo_subset_Ico_self hu)
      rw [(h.angle u hu').deriv]
      exact hcon.trans (h.monotoneOn_ω hm hr hspin ht hu' hu.1.le)
  refine (hlt t ht).not_ge (ge_of_tendsto hT ?_)
  filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
  exact hmono ⟨le_rfl, ht.2⟩ (Ioo_subset_Ico_self hu) hu.1.le

/-- Bounds that hold near an angle `θs` at which the threshold equals `μ`. -/
structure Near (r l μ θs k K : ℝ) (x : ℝ) : Prop where
  sin_mul_cos : k ≤ sin x * cos x
  spin : k ≤ spin r l μ x
  coeff : |contactCoeff r l μ x| ≤ K * |x - θs|

theorem eventually_near (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θs) (h₁ : θs < π / 2)
    (hμ : μP r l θs = μ) : ∃ k K, 0 < k ∧ 0 < K ∧ ∀ᶠ x in 𝓝 θs, Near r l μ θs k K x := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hb : contactCoeff r l μ θs = 0 := by
    rw [contactCoeff_eq hr hl h₀ h₁, hμ, sub_self, mul_zero]
  have hspin : 0 < spin r l μ θs := by
    have h1 : l ^ 2 / r ^ 2 * cos θs * (μ * sin θs - cos θs) = 1 := by
      rw [contactCoeff] at hb
      linarith
    have h2 : 0 < l ^ 2 / r ^ 2 * cos θs := by positivity
    have h3 : 0 < μ * sin θs - cos θs := (mul_pos_iff_of_pos_left h2).1 (h1 ▸ one_pos)
    exact mul_pos (by positivity) h3
  obtain ⟨K, hK, hKb⟩ := (hasDerivAt_contactCoeff r l μ θs).isBigO_sub.exists_pos
  obtain ⟨k, hk₀, hk⟩ := exists_between (lt_min (mul_pos hs hc) hspin)
  refine ⟨k, K, hk₀, hK, ?_⟩
  have c1 : ContinuousAt (fun x ↦ sin x * cos x) θs := by fun_prop
  have c2 : ContinuousAt (spin r l μ) θs := by unfold spin; fun_prop
  filter_upwards [c1.eventually_const_lt (hk.trans_le (min_le_left _ _)),
    c2.eventually_const_lt (hk.trans_le (min_le_right _ _)), hKb.bound] with x h1 h2 h3
  refine ⟨h1.le, h2.le, ?_⟩
  simpa [hb, Real.norm_eq_abs] using h3

/-- The bracket in the singular term of the force equation, in terms of `tan θ`. -/
theorem bracket_eq (r l : ℝ) {x : ℝ} (hc : cos x ≠ 0) :
    3 * sin x ^ 2 - (1 + l ^ 2 / r ^ 2) * cos x ^ 2 =
      cos x ^ 2 * (3 * tan x ^ 2 - (1 + l ^ 2 / r ^ 2)) := by
  have hs : sin x = tan x * cos x := (tan_mul_cos hc).symm
  rw [hs]
  ring

theorem abs_div_sin_mul_cos_le {k x : ℝ} (hk : 0 < k) (h : k ≤ sin x * cos x) :
    |(3 * sin x ^ 2 - cos x ^ 2) / (sin x * cos x)| ≤ 3 / k := by
  have h1 := sin_sq_add_cos_sq x
  rw [abs_div, abs_of_pos (hk.trans_le h)]
  gcongr
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (sin x), sq_nonneg (cos x)]

/-- Approach from below. -/
theorem SlidingMotion.false_of_below (h : SlidingMotion m r l g μ θ ω v N s T) (hm : 0 < m)
    (hr : 0 < r)
    (hl : 0 < l) (hsT : s < T) (h₀ : 0 < θs) (h₁ : θs < π / 2) (hμ : μP r l θs = μ)
    {k K : ℝ} (hk : 0 < k) (hK : 0 < K) (hnear : ∀ t ∈ Ioo s T, Near r l μ θs k K (θ t))
    (hcrit : 1 + l ^ 2 / r ^ 2 ≤ 3 * tan θs ^ 2)
    (hlt : ∀ t ∈ Ioo s T, θ t < θs) (hT : Tendsto θ (𝓝[<] T) (𝓝 θs)) : False := by
  have hts : 0 < tan θs := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  have hspin (t) (ht : t ∈ Ioo s T) : 0 ≤ spin r l μ (θ t) := hk.le.trans (hnear t ht).spin
  obtain ⟨u, hu, hωu⟩ := h.exists_ω_pos hsT hlt hT
  have hsub : Ioo u T ⊆ Ioo s T := Ioo_subset_Ioo_left hu.1.le
  have hωt (t) (ht : t ∈ Ioo u T) : ω u ≤ ω t := h.monotoneOn_ω hm hr hspin hu (hsub ht) ht.1.le
  have hmu := h.mono hu.1.le le_rfl
  have htan (t) (ht : t ∈ Ioo u T) : tan (θ t) < tan θs :=
    tan_lt_tan_of_nonneg_of_lt_pi_div_two (h.acute t (hsub ht)).1.le h₁ (hlt t (hsub ht))
  have hsin (t) (ht : t ∈ Ioo u T) := sin_pos_of_acute (hmu.acute t ht).1 (hmu.acute t ht).2
  have hcos (t) (ht : t ∈ Ioo u T) := cos_pos_of_acute (hmu.acute t ht).1 (hmu.acute t ht).2
  have hfac (t) (ht : t ∈ Ioo u T) := contactCoeff_eq_mul (θ := θ t) hr hl h₀ h₁ hμ (hcos t ht).ne'
  obtain ⟨p, hp⟩ : ∃ p, p = (r ^ 2 + l ^ 2) / (r ^ 2 * tan θs) := ⟨_, rfl⟩
  have hp' : 1 + l ^ 2 / r ^ 2 = tan θs * p := by rw [hp]; field_simp
  simp only [← hp] at hfac
  have hbK (t) (ht : t ∈ Ioo u T) : |contactCoeff r l μ (θ t)| ≤ K * (θs - θ t) := by
    have := (hnear t (hsub ht)).coeff
    rwa [abs_sub_comm, abs_of_pos (sub_pos.2 (hlt t (hsub ht)))] at this
  obtain hple | hple := le_or_gt (tan θs) p
  · -- the other root lies above, so the force would become negative
    have hb (t) (ht : t ∈ Ioo u T) : 0 < contactCoeff r l μ (θ t) := by
      rw [hfac t ht]
      have h1 := htan t ht
      exact mul_pos (pow_pos (hcos t ht) 2) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    refine hmu.false_of_force_falls hm hr hu.2 (ε := 1) (c := l * k * ω u ^ 2) (K := K)
      (M₁ := 9 / k) (M₂ := 3 / k) (by norm_num) (by positivity) hK (by positivity)
      (fun t ht ↦ by simpa using hωu.trans_le (hωt t ht)) (fun t ht ↦ by simpa using hb t ht)
      (fun t ht ↦ by simpa using hlt t (hsub ht))
      (fun t ht ↦ by simpa using (le_abs_self _).trans (hbK t ht)) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) (fun t ht ↦ abs_div_sin_mul_cos_le hk (hnear t (hsub ht)).sin_mul_cos) hT
    · have h1 : k ≤ cos (θ t) := (hnear t (hsub ht)).sin_mul_cos.trans
        (mul_le_of_le_one_left (hcos t ht).le (sin_le_one _))
      have h2 := hωt t ht
      have h3 := hcos t ht
      gcongr
    · have hbt := hb t ht
      have h1 := htan t ht
      have hsc := (hnear t (hsub ht)).sin_mul_cos
      have hE : -9 * contactCoeff r l μ (θ t) ≤
          3 * sin (θ t) ^ 2 - (1 + l ^ 2 / r ^ 2) * cos (θ t) ^ 2 := by
        rw [bracket_eq r l (hcos t ht).ne', hfac t ht, hp']
        have h3 : -9 * ((tan (θ t) - tan θs) * (tan (θ t) - p)) ≤
            3 * tan (θ t) ^ 2 - tan θs * p := by
          rw [hp'] at hcrit
          generalize tan (θ t) = x at h1 ⊢
          generalize tan θs = y at hcrit h1 hts hple ⊢
          have h4 : p ≤ 3 * y := le_of_mul_le_mul_left (by linarith) hts
          -- the claim is affine in `p`; combine the cases `p = y` and `p = 3 * y`
          have h5 : 0 ≤ (3 * y - p) * (12 * x ^ 2 - 18 * x * y + 8 * y ^ 2) :=
            mul_nonneg (by linarith) (by nlinarith [sq_nonneg (4 * x - 3 * y)])
          have h6 : 0 ≤ (p - y) * (12 * ((y - x) * (2 * y - x))) :=
            mul_nonneg (by linarith) (by nlinarith [mul_pos (sub_pos.2 h1) hts])
          have h7 : 0 ≤ 2 * y * (3 * x ^ 2 - y * p + 9 * ((x - y) * (x - p))) := by linarith
          linarith [nonneg_of_mul_nonneg_right h7 (by positivity)]
        calc _ = cos (θ t) ^ 2 * (-9 * ((tan (θ t) - tan θs) * (tan (θ t) - p))) := by ring
          _ ≤ _ := by gcongr
      have hsc₀ := hk.trans_le hsc
      rw [one_mul, div_div, neg_le, ← neg_div, div_le_div_iff₀ (by positivity) hk]
      nlinarith [mul_pos hk hbt, mul_le_mul_of_nonneg_right hsc hbt.le]
  · -- the other root lies below, so the velocity would become infinite
    have hev : ∀ᶠ t in 𝓝[<] T, p < tan (θ t) :=
      ((continuousAt_tan.2 (cos_pos_of_acute h₀ h₁).ne').tendsto.comp hT).eventually_const_lt hple
    obtain ⟨u', hu', hu'p⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hu.2).1 hev
    obtain ⟨w, hw⟩ := nonempty_Ioo.2 hu'.2
    have hsub' : Ioo w T ⊆ Ioo u T := Ioo_subset_Ioo_left (hu'.1.trans hw.1.le)
    have hwu : w ∈ Ioo u T := ⟨hu'.1.trans_lt hw.1, hw.2⟩
    have hμ₀ : 0 < μ := by
      have := sin_pos_of_acute h₀ h₁
      have := cos_pos_of_acute h₀ h₁
      rw [← hμ, μP]
      positivity
    have hmono : MonotoneOn (fun t ↦ v t - l * sin (θ t) * ω t) (Ioo u T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo u T)
        (fun t ht ↦ (hmu.hasDerivAt_centre hm ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ ?_) fun t ht ↦ ?_ <;> rw [interior_Ioo] at ht
      · exact (hmu.hasDerivAt_centre hm ht).differentiableAt.differentiableWithinAt
      · rw [(hmu.hasDerivAt_centre hm ht).deriv]
        exact mul_nonneg hμ₀.le (hmu.normal_nonneg hm ht)
    have hW (t) (ht : t ∈ Ioo w T) : ω t ≤ -(v w - l * sin (θ w) * ω w) / (l * k) := by
      have h1 := hmono hwu (hsub' ht) ht.1.le
      have h2 := hmu.sliding t (hsub' ht)
      have h3 : k ≤ sin (θ t) := (hnear t (hsub (hsub' ht))).sin_mul_cos.trans
        (mul_le_of_le_one_right (hsin t (hsub' ht)).le (cos_le_one _))
      have h4 := hωu.trans_le (hωt t (hsub' ht))
      rw [le_div_iff₀ (by positivity)]
      have h5 : l * k * ω t ≤ l * sin (θ t) * ω t := by gcongr
      simp only at h1
      linarith
    have hb (t) (ht : t ∈ Ioo w T) : contactCoeff r l μ (θ t) < 0 := by
      rw [hfac t (hsub' ht)]
      exact mul_neg_of_pos_of_neg (pow_pos (hcos t (hsub' ht)) 2) (mul_neg_of_neg_of_pos
        (sub_neg.2 (htan t (hsub' ht))) (sub_pos.2 (hu'p ⟨hw.1.trans ht.1, ht.2⟩)))
    exact (hmu.mono hwu.1.le le_rfl).false_of_force_rises hm hr hl hw.2 (ε := 1) (c := k) (K := K)
      hk hK (fun t ht ↦ by simpa using hωu.trans_le (hωt t (hsub' ht)))
      (fun t ht ↦ by simpa using hb t ht) (fun t ht ↦ by simpa using hlt t (hsub (hsub' ht)))
      (fun t ht ↦ by simpa using (neg_le_abs _).trans (hbK t (hsub' ht)))
      (fun t ht ↦ (hnear t (hsub (hsub' ht))).spin)
      (fun t ht ↦ ⟨by simpa using hW t ht, hW t ht⟩) hT

/-- Approach from above. -/
theorem SlidingMotion.false_of_above (h : SlidingMotion m r l g μ θ ω v N s T) (hm : 0 < m)
    (hr : 0 < r)
    (hl : 0 < l) (hg : 0 < g) (hsT : s < T) (h₀ : 0 < θs) (h₁ : θs < π / 2)
    (hμ : μP r l θs = μ)
    {k K : ℝ} (hk : 0 < k) (hK : 0 < K) (hnear : ∀ t ∈ Ioo s T, Near r l μ θs k K (θ t))
    (hcrit : 1 + l ^ 2 / r ^ 2 ≤ 3 * tan θs ^ 2)
    (hlt : ∀ t ∈ Ioo s T, θs < θ t) (hT : Tendsto θ (𝓝[<] T) (𝓝 θs)) : False := by
  have hts : 0 < tan θs := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  have hspin (t) (ht : t ∈ Ioo s T) : 0 ≤ spin r l μ (θ t) := hk.le.trans (hnear t ht).spin
  have hω := h.ω_neg hm hr hspin hlt hT
  have htan (t) (ht : t ∈ Ioo s T) : tan θs < tan (θ t) :=
    tan_lt_tan_of_nonneg_of_lt_pi_div_two h₀.le (h.acute t ht).2 (hlt t ht)
  have hsin (t) (ht : t ∈ Ioo s T) := sin_pos_of_acute (h.acute t ht).1 (h.acute t ht).2
  have hcos (t) (ht : t ∈ Ioo s T) := cos_pos_of_acute (h.acute t ht).1 (h.acute t ht).2
  have hfac (t) (ht : t ∈ Ioo s T) := contactCoeff_eq_mul (θ := θ t) hr hl h₀ h₁ hμ (hcos t ht).ne'
  obtain ⟨p, hp⟩ : ∃ p, p = (r ^ 2 + l ^ 2) / (r ^ 2 * tan θs) := ⟨_, rfl⟩
  have hp' : 1 + l ^ 2 / r ^ 2 = tan θs * p := by rw [hp]; field_simp
  simp only [← hp] at hfac
  have hbK (t) (ht : t ∈ Ioo s T) : |contactCoeff r l μ (θ t)| ≤ K * (θ t - θs) := by
    have := (hnear t ht).coeff
    rwa [abs_of_pos (sub_pos.2 (hlt t ht))] at this
  obtain hple | hple := lt_or_ge (tan θs) p
  · -- the other root lies above, so the force would become negative
    have hev : ∀ᶠ t in 𝓝[<] T, tan (θ t) < p :=
      ((continuousAt_tan.2 (cos_pos_of_acute h₀ h₁).ne').tendsto.comp hT).eventually_lt_const hple
    obtain ⟨u, hu, hup⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hsT).1 hev
    have hsub : Ioo u T ⊆ Ioo s T := Ioo_subset_Ioo_left hu.1
    have hb (t) (ht : t ∈ Ioo u T) : contactCoeff r l μ (θ t) < 0 := by
      rw [hfac t (hsub ht)]
      exact mul_neg_of_pos_of_neg (pow_pos (hcos t (hsub ht)) 2) (mul_neg_of_pos_of_neg
        (sub_pos.2 (htan t (hsub ht))) (sub_neg.2 (hup ht)))
    refine (h.mono hu.1 le_rfl).false_of_force_falls hm hr hu.2 (ε := -1) (c := k * g) (K := K)
      (M₁ := 0) (M₂ := 3 / k) (by norm_num) (by positivity) hK le_rfl
      (fun t ht ↦ by simpa using hω t (hsub ht)) (fun t ht ↦ by simpa using hb t ht)
      (fun t ht ↦ by simpa using hlt t (hsub ht))
      (fun t ht ↦ by simpa using (neg_le_abs _).trans (hbK t (hsub ht))) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) (fun t ht ↦ abs_div_sin_mul_cos_le hk (hnear t (hsub ht)).sin_mul_cos) hT
    · have h1 := hsin t (hsub ht)
      have h2 := hcos t (hsub ht)
      have h3 := h.force_eq hm hr (hsub ht)
      have h4 := mul_nonpos_of_nonneg_of_nonpos (h.normal_nonneg hm (hsub ht)) (hb t ht).le
      have h5 : g ≤ l * sin (θ t) * ω t ^ 2 := by linarith
      calc k * g ≤ sin (θ t) * cos (θ t) * g := by
            gcongr
            exact (hnear t (hsub ht)).sin_mul_cos
        _ ≤ 1 * cos (θ t) * (l * sin (θ t) * ω t ^ 2) := by
            gcongr
            exact sin_le_one _
        _ ≤ 1 * cos (θ t) * (l * 1 * ω t ^ 2) := by
            gcongr
            exact sin_le_one _
        _ = l * cos (θ t) * ω t ^ 2 := by ring
    · have h1 := hsin t (hsub ht)
      have h2 := hcos t (hsub ht)
      have h3 := htan t (hsub ht)
      have hE : 0 ≤ 3 * sin (θ t) ^ 2 - (1 + l ^ 2 / r ^ 2) * cos (θ t) ^ 2 := by
        rw [bracket_eq r l h2.ne']
        exact mul_nonneg (sq_nonneg _) (by nlinarith)
      have h4 := div_nonpos_of_nonneg_of_nonpos (div_nonneg hE (mul_pos h1 h2).le) (hb t ht).le
      linarith
  · -- the other root lies below, so the velocity would become infinite
    obtain ⟨u, hu⟩ := nonempty_Ioo.2 hsT
    have hsub : Ioo u T ⊆ Ioo s T := Ioo_subset_Ioo_left hu.1.le
    have hb (t) (ht : t ∈ Ioo u T) : 0 < contactCoeff r l μ (θ t) := by
      rw [hfac t (hsub ht)]
      have h1 := htan t (hsub ht)
      exact mul_pos (pow_pos (hcos t (hsub ht)) 2) (mul_pos (by linarith) (by linarith))
    exact (h.mono hu.1.le le_rfl).false_of_force_rises hm hr hl hu.2 (ε := -1) (c := k) (K := K)
      (W := -ω u) hk hK (fun t ht ↦ by simpa using hω t (hsub ht))
      (fun t ht ↦ by simpa using hb t ht) (fun t ht ↦ by simpa using hlt t (hsub ht))
      (fun t ht ↦ by simpa using (le_abs_self _).trans (hbK t (hsub ht)))
      (fun t ht ↦ (hnear t (hsub ht)).spin)
      (fun t ht ↦ ⟨by simpa using h.monotoneOn_ω hm hr hspin hu (hsub ht) ht.1.le,
        by linarith [hω t (hsub ht), hω u hu]⟩) hT

/-- For `μ ≤ μCrit` no sliding motion approaches an angle at which the threshold equals `μ`; first
version, for motions that do not pass through that angle. -/
theorem SlidingMotion.false_of_tendsto_of_ne (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m)
    (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) (ht₀ : t₀ < T) (h₀ : 0 < θs) (h₁ : θs < π / 2)
    (hμ : μP r l θs = μ) (hμc : μ ≤ μCrit r l) (hne : ∀ t ∈ Ioo t₀ T, θ t ≠ θs)
    (hT : Tendsto θ (𝓝[<] T) (𝓝 θs)) : False := by
  obtain ⟨k, K, hk, hK, hnear⟩ := eventually_near hr hl h₀ h₁ hμ
  obtain ⟨s, hs, hnear⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht₀).1 (hT.eventually hnear)
  have hsub : Ioo s T ⊆ Ioo t₀ T := Ioo_subset_Ioo_left hs.1
  have hms := h.mono hs.1 le_rfl
  have hcrit : 1 + l ^ 2 / r ^ 2 ≤ 3 * tan θs ^ 2 := by
    have := le_tan_sq_of_le_μCrit hr hl h₀ h₁ (hμ.trans_le hμc)
    rw [← sub_nonneg] at this ⊢
    have e : 3 * tan θs ^ 2 - (1 + l ^ 2 / r ^ 2) =
        (3 * (r ^ 2 * tan θs ^ 2) - (r ^ 2 + l ^ 2)) / r ^ 2 := by field_simp
    rw [e]
    positivity
  have hcont : ContinuousOn θ (Ioo s T) :=
    fun t ht ↦ (h.angle t (hsub ht)).continuousAt.continuousWithinAt
  by_cases hex : ∃ a ∈ Ioo s T, θ a < θs
  · obtain ⟨a, ha, haθ⟩ := hex
    refine hms.false_of_below hm hr hl hs.2 h₀ h₁ hμ hk hK (fun t ht ↦ hnear ht) hcrit
      (fun t ht ↦ ?_) hT
    by_contra hcon
    obtain ⟨b, hb, hbθ⟩ := isPreconnected_Ioo.intermediate_value ha ht hcont
      ⟨haθ.le, not_lt.1 hcon⟩
    exact hne b (hsub hb) hbθ
  · push Not at hex
    exact hms.false_of_above hm hr hl hg hs.2 h₀ h₁ hμ hk hK (fun t ht ↦ hnear ht) hcrit
      (fun t ht ↦ lt_of_le_of_ne (hex t ht) (hne t (hsub ht)).symm) hT

/-- **For `μ ≤ μCrit` a sliding motion never meets the Painlevé threshold.** -/
theorem SlidingMotion.μP_ne (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m) (hr : 0 < r)
    (hl : 0 < l)
    (hg : 0 < g) (hμc : μ ≤ μCrit r l) (ht : t ∈ Ioo t₀ T) : μP r l (θ t) ≠ μ := by
  intro hμ
  obtain ⟨h₀, h₁⟩ := h.acute t ht
  have hb : contactCoeff r l μ (θ t) = 0 := by
    rw [contactCoeff_eq hr hl h₀ h₁, hμ, sub_self, mul_zero]
  have hω : ω t ≠ 0 := by
    intro h0
    have := h.sq_of_contactCoeff_eq_zero hm hr ht hb
    rw [h0] at this
    norm_num at this
    exact hg.ne this
  have hev : ∀ᶠ u in 𝓝[<] t, θ u ≠ θ t :=
    ((h.angle t ht).eventually_ne hω).filter_mono (nhdsWithin_mono _ fun u hu ↦ ne_of_lt hu)
  obtain ⟨s, hs, hne⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht.1).1 hev
  exact (h.mono hs.1 ht.2.le).false_of_tendsto_of_ne hm hr hl hg hs.2 h₀ h₁ hμ hμc
    (fun u hu ↦ hne hu) ((h.angle t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- **For `μ ≤ μCrit` no sliding motion reaches the Painlevé threshold.** -/
theorem μCrit_lt_of_reachesThreshold (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g)
    (h : ReachesThreshold m r l g μ) : μCrit r l < μ := by
  obtain ⟨θ, ω, v, N, t₀, T, θs, ht₀, h, h₀, h₁, hμ, hT⟩ := h
  by_contra! hμc
  exact h.false_of_tendsto_of_ne hm hr hl hg ht₀ h₀ h₁ hμ hμc
    (fun t ht hθ ↦ h.μP_ne hm hr hl hg hμc ht (hθ ▸ hμ)) hT

end LeanPainleve
