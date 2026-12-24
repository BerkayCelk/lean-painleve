import LeanPainleve.SingularFlow

/-!
# Where a diverging multiplier leads

The converse of `exists_singular_motion`: if the multiplier `N` in `x' = W₁ x - N • W₂ x`,
`P x * N + b x = 0`, tends to infinity while `x` stays bounded and `N` is integrable, then `x`
converges to a state with `P = b = 0`, and the rates of `P` and `b` satisfy the condition of
`exists_singular_motion` up to equality and a common change of sign.
-/

namespace LeanPainleve

open Real Set Filter Topology Metric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a T : ℝ}

theorem norm_sub_le_of_deriv {x x' : ℝ → F} {B B' : ℝ → ℝ}
    (hx : ∀ t ∈ Ioo a T, HasDerivAt x (x' t) t) (hB : ∀ t ∈ Ioo a T, HasDerivAt B (B' t) t)
    (hle : ∀ t ∈ Ioo a T, ‖x' t‖ ≤ B' t) {s t : ℝ} (hs : s ∈ Ioo a T) (ht : t ∈ Ioo a T)
    (hst : s ≤ t) : ‖x t - x s‖ ≤ B t - B s := by
  have hsub : Icc s t ⊆ Ioo a T := fun u hu ↦ ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
  have hsub' : Ico s t ⊆ Ioo a T := Ico_subset_Icc_self.trans hsub
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t ↦ x t - x s) (f' := x')
    (B := fun t ↦ B t - B s) (B' := B')
    (fun u hu ↦ ((hx u (hsub hu)).sub_const _).continuousAt.continuousWithinAt)
    (fun u hu ↦ ((hx u (hsub' hu)).sub_const _).hasDerivWithinAt) (by simp)
    (fun u hu ↦ ((hB u (hsub hu)).sub_const _).continuousAt.continuousWithinAt)
    (fun u hu ↦ ((hB u (hsub' hu)).sub_const _).hasDerivWithinAt) (fun u hu ↦ hle u (hsub' hu))
    (right_mem_Icc.2 hst)

/-- A curve whose speed is bounded by the derivative of a bounded function has a limit. -/
theorem exists_tendsto_of_deriv [CompleteSpace F] (haT : a < T) {x x' : ℝ → F} {B B' : ℝ → ℝ}
    (hx : ∀ t ∈ Ioo a T, HasDerivAt x (x' t) t) (hB : ∀ t ∈ Ioo a T, HasDerivAt B (B' t) t)
    (hle : ∀ t ∈ Ioo a T, ‖x' t‖ ≤ B' t) {M : ℝ} (hM : ∀ t ∈ Ioo a T, B t ≤ M) :
    ∃ l, Tendsto x (𝓝[<] T) (𝓝 l) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  have hbdd : BddAbove (B '' Ioo a T) := ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hM t ht⟩
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, h1⟩ := exists_lt_of_lt_csSup ((nonempty_Ioo.2 haT).image B)
    (sub_lt_self (sSup (B '' Ioo a T)) hε)
  have hsub {t} (ht : t ∈ Ioo t₁ T) : t ∈ Ioo a T := ⟨ht₁.1.trans ht.1, ht.2⟩
  have key {s t} (hs : s ∈ Ioo t₁ T) (ht : t ∈ Ioo t₁ T) (hst : s ≤ t) : ‖x t - x s‖ < ε := by
    have h2 := norm_sub_le_of_deriv hx hB hle (hsub hs) (hsub ht) hst
    have h3 := (norm_nonneg _).trans (norm_sub_le_of_deriv hx hB hle ht₁ (hsub hs) hs.1.le)
    have h4 := le_csSup hbdd ⟨t, hsub ht, rfl⟩
    linarith
  refine ⟨x '' Ioo t₁ T, image_mem_map (Ioo_mem_nhdsLT ht₁.2), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rcases le_total s t with h | h
  · rw [dist_comm, dist_eq_norm]; exact key hs ht h
  · rw [dist_eq_norm]; exact key ht hs h

/-- The rates `α₁` of `p` and `-α₃ N` of `b` when `N = -b / p` tends to infinity. -/
theorem rates_of_diverging (haT : a < T) {p p' b b' N : ℝ → ℝ} {α₁ α₃ : ℝ}
    (hp : ∀ t ∈ Ioo a T, HasDerivAt p (p' t) t) (hb : ∀ t ∈ Ioo a T, HasDerivAt b (b' t) t)
    (he : ∀ t ∈ Ioo a T, p t * N t + b t = 0) (hN : Tendsto N (𝓝[<] T) atTop)
    (hb0 : Tendsto b (𝓝[<] T) (𝓝 0)) (hp' : Tendsto p' (𝓝[<] T) (𝓝 α₁))
    (hb' : Tendsto (fun t ↦ b' t / N t) (𝓝[<] T) (𝓝 (-α₃))) : α₃ ^ 2 ≤ α₁ * α₃ := by
  by_contra! hc
  have h3 : α₃ ≠ 0 := by rintro rfl; simp at hc
  have hr : α₁ / α₃ < 1 := by
    have h4 : α₁ / α₃ = α₁ * α₃ / α₃ ^ 2 := by field_simp
    rw [h4, div_lt_one (by positivity)]
    exact hc
  obtain ⟨q, hq, hq1⟩ := exists_between hr
  have e1 : ∀ᶠ t in 𝓝[<] T, p' t / α₃ < q := (hp'.div_const α₃).eventually_lt_const hq
  have e2 : ∀ᶠ t in 𝓝[<] T, b' t / N t / α₃ < -q := (hb'.div_const α₃).eventually_lt_const (by
    rw [neg_div, div_self h3]; linarith)
  have e2' : ∀ᶠ t in 𝓝[<] T, b' t / N t / α₃ < 0 := (hb'.div_const α₃).eventually_lt_const (by
    rw [neg_div, div_self h3]; norm_num)
  obtain ⟨t₁, ht₁, hall⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' haT).1
    (e1.and (e2.and (e2'.and ((hN.eventually_gt_atTop 0).and (Ioo_mem_nhdsLT haT)))))
  have ht₁ : t₁ < T := ht₁
  -- `b / α₃` decreases to zero
  have db (t) (ht : t ∈ Ioo t₁ T) : HasDerivAt (fun t ↦ b t / α₃) (b' t / α₃) t :=
    (hb t (hall ht).2.2.2.2).div_const _
  have hanti : StrictAntiOn (fun t ↦ b t / α₃) (Ioo t₁ T) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht ↦ (db t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    obtain ⟨-, -, h5, h6, -⟩ := hall ht
    rw [(db t ht).deriv]
    have h7 : b' t / α₃ = b' t / N t / α₃ * N t := by field_simp
    rw [h7]
    exact mul_neg_of_neg_of_pos h5 h6
  have hbpos (t) (ht : t ∈ Ioo t₁ T) : 0 < b t / α₃ := by
    obtain ⟨s, hs⟩ := nonempty_Ioo.2 ht.2
    have hs' : s ∈ Ioo t₁ T := ⟨ht.1.trans hs.1, hs.2⟩
    refine lt_of_le_of_lt ?_ (hanti ht hs' hs.1)
    have h0 : Tendsto (fun t ↦ b t / α₃) (𝓝[<] T) (𝓝 0) := by simpa using hb0.div_const α₃
    refine le_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with u hu
    exact (hanti hs' ⟨hs'.1.trans hu.1, hu.2⟩ hu.1).le
  have hpneg (t) (ht : t ∈ Ioo t₁ T) : p t / α₃ < 0 := by
    obtain ⟨-, -, -, h6, h7⟩ := hall ht
    have h8 : p t / α₃ * N t = -(b t / α₃) := by
      field_simp
      linarith [he t h7]
    by_contra! h9
    linarith [mul_nonneg h9 h6.le, hbpos t ht]
  -- so the quotient decreases
  have dN (t) (ht : t ∈ Ioo t₁ T) : HasDerivAt (fun t ↦ -(b t / α₃) / (p t / α₃))
      ((-(b' t / α₃) * (p t / α₃) - -(b t / α₃) * (p' t / α₃)) / (p t / α₃) ^ 2) t :=
    (db t ht).fun_neg.fun_div ((hp t (hall ht).2.2.2.2).div_const _) (hpneg t ht).ne
  have hNeq (t) (ht : t ∈ Ioo t₁ T) : N t = -(b t / α₃) / (p t / α₃) := by
    rw [eq_div_iff (hpneg t ht).ne]
    field_simp
    linarith [he t (hall ht).2.2.2.2]
  have hNanti : AntitoneOn (fun t ↦ -(b t / α₃) / (p t / α₃)) (Ioo t₁ T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun t ht ↦ (dN t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) fun t ht ↦ ?_ <;>
      rw [interior_Ioo] at ht
    · exact (dN t ht).differentiableAt.differentiableWithinAt
    · rw [(dN t ht).deriv]
      obtain ⟨h4, h5, -, h6, h7⟩ := hall ht
      have h8 : b t / α₃ = -(p t / α₃ * N t) := by
        field_simp
        linarith [he t h7]
      have h9 : b' t / α₃ = b' t / N t / α₃ * N t := by field_simp
      have h10 : -(b' t / α₃) * (p t / α₃) - -(b t / α₃) * (p' t / α₃) =
          -(p t / α₃) * N t * (b' t / N t / α₃ + p' t / α₃) := by
        rw [h8, h9]
        ring
      rw [h10]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have h11 := mul_pos (neg_pos.2 (hpneg t ht)) h6
      nlinarith
  obtain ⟨t₂, ht₂⟩ := nonempty_Ioo.2 ht₁
  obtain ⟨t, h4, h5⟩ := ((hN.eventually_gt_atTop (N t₂)).and (Ioo_mem_nhdsLT ht₂.2)).exists
  have ht : t ∈ Ioo t₁ T := ⟨ht₂.1.trans h5.1, h5.2⟩
  have h6 := hNanti ht₂ ht h5.1.le
  simp only [← hNeq t ht, ← hNeq t₂ ht₂] at h6
  linarith

/-- **Limit of a motion with a diverging multiplier.** -/
theorem limit_of_diverging [FiniteDimensional ℝ F] {P b : F → ℝ} {W₁ W₂ : F → F}
    (hP : ContDiff ℝ 1 P) (hb : ContDiff ℝ 1 b) (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (horth : ∀ x, fderiv ℝ P x (W₂ x) = 0) (haT : a < T) {x : ℝ → F} {N B : ℝ → ℝ}
    (hx : ∀ t ∈ Ioo a T, HasDerivAt x (W₁ (x t) - N t • W₂ (x t)) t)
    (he : ∀ t ∈ Ioo a T, P (x t) * N t + b (x t) = 0) (hN0 : ∀ t ∈ Ioo a T, 0 ≤ N t)
    (hN : Tendsto N (𝓝[<] T) atTop) {R : ℝ} (hR : ∀ t ∈ Ioo a T, ‖x t‖ ≤ R)
    (hB : ∀ t ∈ Ioo a T, HasDerivAt B (N t) t) {M : ℝ} (hM : ∀ t ∈ Ioo a T, B t ≤ M) :
    ∃ x₀, Tendsto x (𝓝[<] T) (𝓝 x₀) ∧ P x₀ = 0 ∧ b x₀ = 0 ∧
      fderiv ℝ b x₀ (W₂ x₀) ^ 2 ≤ fderiv ℝ P x₀ (W₁ x₀) * fderiv ℝ b x₀ (W₂ x₀) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hP' := hP.differentiable (by norm_num)
  have hb' := hb.differentiable (by norm_num)
  have hK := isCompact_closedBall (0 : F) R
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hW₁.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hW₂.continuousOn
  have hxm (t) (ht : t ∈ Ioo a T) : x t ∈ closedBall (0 : F) R := by simpa using hR t ht
  obtain ⟨x₀, hx₀⟩ := exists_tendsto_of_deriv haT hx
    (B := fun t ↦ C₁ * t + |C₂| * B t) (B' := fun t ↦ C₁ + |C₂| * N t) (fun t ht ↦ by
      simpa using ((hasDerivAt_id t).const_mul C₁).fun_add ((hB t ht).const_mul |C₂|)) (fun t ht ↦ by
      refine (norm_sub_le _ _).trans (add_le_add (hC₁ _ (hxm t ht)) ?_)
      rw [norm_smul, norm_of_nonneg (hN0 t ht), mul_comm]
      gcongr
      · exact hN0 t ht
      · exact (hC₂ _ (hxm t ht)).trans (le_abs_self _))
    (M := |C₁| * max |a| |T| + |C₂| * M) (fun t ht ↦ by
      have h1 : C₁ * t ≤ |C₁| * max |a| |T| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        gcongr
        exact abs_le_max_abs_abs ht.1.le ht.2.le
      have h2 := mul_le_mul_of_nonneg_left (hM t ht) (abs_nonneg C₂)
      linarith)
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T := Ioo_mem_nhdsLT haT
  have tP : Tendsto (fun t ↦ P (x t)) (𝓝[<] T) (𝓝 (P x₀)) := (hP.continuous.tendsto x₀).comp hx₀
  have tb : Tendsto (fun t ↦ b (x t)) (𝓝[<] T) (𝓝 (b x₀)) := (hb.continuous.tendsto x₀).comp hx₀
  have hP0 : P x₀ = 0 := by
    have h1 : Tendsto (fun t ↦ -b (x t) / N t) (𝓝[<] T) (𝓝 0) := tb.neg.div_atTop hN
    refine tendsto_nhds_unique (tP.congr' ?_) h1
    filter_upwards [hev, hN.eventually_gt_atTop 0] with t ht hNt
    rw [eq_div_iff hNt.ne']
    linarith [he t ht]
  have dP (t) (ht : t ∈ Ioo a T) :
      HasDerivAt (fun t ↦ P (x t)) (fderiv ℝ P (x t) (W₁ (x t))) t := by
    refine ((hP' (x t)).hasFDerivAt.comp_hasDerivAt t (hx t ht)).congr_deriv ?_
    rw [map_sub, map_smul, horth, smul_zero, sub_zero]
  have db (t) (ht : t ∈ Ioo a T) : HasDerivAt (fun t ↦ b (x t))
      (fderiv ℝ b (x t) (W₁ (x t)) - N t * fderiv ℝ b (x t) (W₂ (x t))) t := by
    refine ((hb' (x t)).hasFDerivAt.comp_hasDerivAt t (hx t ht)).congr_deriv ?_
    rw [map_sub, map_smul, smul_eq_mul]
  have c₁ : Continuous fun x ↦ fderiv ℝ P x (W₁ x) :=
    (hP.continuous_fderiv (by norm_num)).clm_apply hW₁
  have c₂ : Continuous fun x ↦ fderiv ℝ b x (W₁ x) :=
    (hb.continuous_fderiv (by norm_num)).clm_apply hW₁
  have c₃ : Continuous fun x ↦ fderiv ℝ b x (W₂ x) :=
    (hb.continuous_fderiv (by norm_num)).clm_apply hW₂
  have hb0 : b x₀ = 0 := by
    by_contra hne
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn c₁.continuousOn
    have hC' : 0 < |C| + 1 := by positivity
    have hPle (t) (ht : t ∈ Ioo a T) : |P (x t)| ≤ (|C| + 1) * (T - t) := by
      have h1 : Tendsto (fun s ↦ ‖P (x s) - P (x t)‖) (𝓝[<] T) (𝓝 ‖P x₀ - P (x t)‖) :=
        (tP.sub_const _).norm
      have h2 : Tendsto (fun s : ℝ ↦ (|C| + 1) * s - (|C| + 1) * t) (𝓝[<] T)
          (𝓝 ((|C| + 1) * T - (|C| + 1) * t)) :=
        ((tendsto_id.const_mul _).sub_const _).mono_left nhdsWithin_le_nhds
      have h3 := le_of_tendsto_of_tendsto h1 h2 (by
        filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
        refine norm_sub_le_of_deriv dP (B := fun s ↦ (|C| + 1) * s) (B' := fun _ ↦ |C| + 1)
          (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul (|C| + 1)) (fun s hs ↦ ?_) ht
          ⟨ht.1.trans hs.1, hs.2⟩ hs.1.le
        exact ((hC _ (hxm s hs)).trans (le_abs_self _)).trans (by linarith))
      rw [hP0, zero_sub, norm_neg, norm_eq_abs] at h3
      linarith
    have hbig := tb.abs.eventually_const_lt (half_lt_self (abs_pos.2 hne))
    obtain ⟨t₁, ht₁, hall⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' haT).1 (hbig.and hev)
    have hBt := tendsto_atTop_of_le_deriv (c := |b x₀| / 2 / (|C| + 1)) ht₁
      (div_pos (half_pos (abs_pos.2 hne)) hC') (fun t ht ↦ hB t (hall ht).2) (fun t ht ↦ by
        obtain ⟨h1, h2⟩ := hall ht
        have h3 : |P (x t)| * N t = |b (x t)| := by
          have h5 : b (x t) = -(P (x t) * N t) := by linarith [he t h2]
          rw [h5, abs_neg, abs_mul, abs_of_nonneg (hN0 t h2)]
        have h4 := mul_le_mul_of_nonneg_right (hPle t h2) (hN0 t h2)
        rw [div_div, div_le_iff₀ (mul_pos hC' (sub_pos.2 ht.2))]
        nlinarith)
    obtain ⟨t, h1, h2⟩ := ((hBt.eventually_gt_atTop M).and hev).exists
    exact (hM t h2).not_gt h1
  refine ⟨x₀, hx₀, hP0, hb0, rates_of_diverging haT dP db he hN (hb0 ▸ tb)
    ((c₁.tendsto x₀).comp hx₀) ?_⟩
  have h1 : Tendsto (fun t ↦ fderiv ℝ b (x t) (W₁ (x t)) / N t - fderiv ℝ b (x t) (W₂ (x t)))
      (𝓝[<] T) (𝓝 (0 - fderiv ℝ b x₀ (W₂ x₀))) :=
    (((c₂.tendsto x₀).comp hx₀).div_atTop hN).sub ((c₃.tendsto x₀).comp hx₀)
  rw [zero_sub] at h1
  refine h1.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with t ht
  field_simp

end LeanPainleve
