import LeanPainleve.Reachable

/-!
# When the normal force tends to infinity

The normal force of a sliding motion can tend to infinity only if the motion reaches the Painlevé
threshold, hence only for `μCrit < μ`.
-/

namespace LeanPainleve

open Real Set Filter Topology

variable {m r l g μ : ℝ} {θ ω v N : ℝ → ℝ} {t₀ T : ℝ}

/-- A function with monotone derivative and values in `[a, b]` has a limit at the right end. -/
theorem exists_tendsto_of_monotone_deriv {f f' : ℝ → ℝ} {s a b : ℝ} (hsT : s < T)
    (hf : ∀ t ∈ Ioo s T, HasDerivAt f (f' t) t) (hf' : MonotoneOn f' (Ioo s T))
    (hab : ∀ t ∈ Ioo s T, f t ∈ Icc a b) : ∃ y ∈ Icc a b, Tendsto f (𝓝[<] T) (𝓝 y) := by
  suffices h : ∃ y, Tendsto f (𝓝[<] T) (𝓝 y) by
    obtain ⟨y, hy⟩ := h
    refine ⟨y, isClosed_Icc.mem_of_tendsto hy ?_, hy⟩
    filter_upwards [Ioo_mem_nhdsLT hsT] with t ht using hab t ht
  by_cases hex : ∃ u ∈ Ioo s T, 0 ≤ f' u
  · obtain ⟨u, hu, hu0⟩ := hex
    have hsub : Ioo u T ⊆ Ioo s T := Ioo_subset_Ioo_left hu.1.le
    have hmono : MonotoneOn f (Ioo u T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo u T)
        (continuousOn_of_hasDerivAt fun t ht ↦ hf t (hsub ht)) (fun t ht ↦ ?_) fun t ht ↦ ?_ <;>
        rw [interior_Ioo] at ht
      · exact (hf t (hsub ht)).differentiableAt.differentiableWithinAt
      · rw [(hf t (hsub ht)).deriv]
        exact hu0.trans (hf' hu (hsub ht) ht.1.le)
    exact ⟨_, hmono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hu.2)
      ⟨b, by rintro _ ⟨t, ht, rfl⟩; exact (hab t (hsub ht)).2⟩⟩
  · push Not at hex
    have hmono : MonotoneOn (fun t ↦ -f t) (Ioo s T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo s T)
        (continuousOn_of_hasDerivAt fun t ht ↦ (hf t ht).neg) (fun t ht ↦ ?_) fun t ht ↦ ?_ <;>
        rw [interior_Ioo] at ht
      · exact (hf t ht).neg.differentiableAt.differentiableWithinAt
      · refine (hf t ht).neg.deriv.symm ▸ ?_
        exact neg_nonneg.2 (hex t ht).le
    have h := (hmono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hsT)
      ⟨-a, by rintro _ ⟨t, ht, rfl⟩; exact neg_le_neg (hab t ht).1⟩).neg
    simp only [neg_neg] at h
    exact ⟨_, h⟩

/-- **If the normal force tends to infinity, the motion reaches the Painlevé threshold.** -/
theorem SlidingMotion.reaches_of_tendsto_atTop (h : SlidingMotion m r l g μ θ ω v N t₀ T)
    (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) (ht₀ : t₀ < T)
    (hN : Tendsto N (𝓝[<] T) atTop) :
    ∃ θs, 0 < θs ∧ θs < π / 2 ∧ μP r l θs = μ ∧ Tendsto θ (𝓝[<] T) (𝓝 θs) := by
  have hn : Tendsto (fun t ↦ N t / m) (𝓝[<] T) atTop := hN.atTop_div_const hm
  obtain ⟨s, hs, hns⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht₀).1
    (hn.eventually_gt_atTop (2 * g))
  have hsub : Ioo s T ⊆ Ioo t₀ T := Ioo_subset_Ioo_left hs.1
  have hmo := h.mono hs.1 le_rfl
  have hsin (t) (ht : t ∈ Ioo s T) := sin_pos_of_acute (hmo.acute t ht).1 (hmo.acute t ht).2
  have hcos (t) (ht : t ∈ Ioo s T) := cos_pos_of_acute (hmo.acute t ht).1 (hmo.acute t ht).2
  have hq : 0 < l ^ 2 / r ^ 2 := by positivity
  -- a large force needs a small coefficient, which bounds the angle away from `0`
  have hb (t) (ht : t ∈ Ioo s T) : contactCoeff r l μ (θ t) < 1 / 2 := by
    by_contra! hcon
    have h1 : 2 * g < N t / m := hns ht
    have h2 := hmo.force_eq hm hr ht
    have h3 : 0 ≤ l * sin (θ t) * ω t ^ 2 :=
      mul_nonneg (mul_pos hl (hsin t ht)).le (sq_nonneg _)
    nlinarith
  have hμs (t) (ht : t ∈ Ioo s T) : 1 / 2 < l ^ 2 / r ^ 2 * (cos (θ t) *
      (μ * sin (θ t) - cos (θ t))) := by
    have := hb t ht
    rw [contactCoeff] at this
    linarith
  have hd (t) (ht : t ∈ Ioo s T) : 0 < μ * sin (θ t) - cos (θ t) :=
    (mul_pos_iff_of_pos_left (hcos t ht)).1 ((mul_pos_iff_of_pos_left hq).1
      (one_half_pos.trans (hμs t ht)))
  have hspin (t) (ht : t ∈ Ioo s T) : 0 ≤ spin r l μ (θ t) :=
    mul_nonneg (by positivity) (hd t ht).le
  obtain ⟨u, hu⟩ := nonempty_Ioo.2 hs.2
  have hμ₀ : 0 < μ := by
    have h1 := hd u hu
    have h2 := hcos u hu
    exact (mul_pos_iff_of_pos_right (hsin u hu)).1 (by linarith)
  have hω := hmo.monotoneOn_ω hm hr hspin
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1 / (2 * (l ^ 2 / r ^ 2 * μ)) := ⟨_, rfl⟩
  have hσ₀ : 0 < σ := by rw [hσ]; positivity
  have hsinσ (t) (ht : t ∈ Ioo s T) : σ ≤ sin (θ t) := by
    rw [hσ, div_le_iff₀ (by positivity)]
    have h1 : cos (θ t) * (μ * sin (θ t) - cos (θ t)) ≤ 1 * (μ * sin (θ t)) := by
      have := hcos t ht
      have := hd t ht
      gcongr
      · exact cos_le_one _
      · linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hq.le
    linarith [hμs t ht]
  -- the angular velocity is bounded, because the contact point keeps sliding
  have hcm : MonotoneOn (fun t ↦ v t - l * sin (θ t) * ω t) (Ioo s T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo s T)
      (continuousOn_of_hasDerivAt fun t ht ↦ hmo.hasDerivAt_centre hm ht)
      (fun t ht ↦ ?_) fun t ht ↦ ?_ <;> rw [interior_Ioo] at ht
    · exact (hmo.hasDerivAt_centre hm ht).differentiableAt.differentiableWithinAt
    · rw [(hmo.hasDerivAt_centre hm ht).deriv]
      exact mul_nonneg hμ₀.le (hmo.normal_nonneg hm ht)
  obtain ⟨W, hW⟩ : ∃ W, ∀ t ∈ Ioo u T, |ω t| ≤ W := by
    refine ⟨max (-ω u) (|v u - l * sin (θ u) * ω u| / (l * σ)), fun t ht ↦ abs_le'.2 ⟨?_, ?_⟩⟩
    · have ht' : t ∈ Ioo s T := ⟨hu.1.trans ht.1, ht.2⟩
      refine le_max_of_le_right ?_
      obtain hneg | hpos := le_or_gt (ω t) 0
      · exact hneg.trans (by positivity)
      have h1 := hcm hu ht' ht.1.le
      have h2 := hmo.sliding t ht'
      have h3 : l * σ * ω t ≤ l * sin (θ t) * ω t := by
        gcongr
        exact hsinσ t ht'
      have h4 := neg_abs_le (v u - l * sin (θ u) * ω u)
      simp only at h1
      rw [le_div_iff₀ (by positivity)]
      linarith
    · exact le_max_of_le_left (neg_le_neg (hω hu ⟨hu.1.trans ht.1, ht.2⟩ ht.1.le))
  -- hence the coefficient tends to zero
  have hb0 : Tendsto (fun t ↦ contactCoeff r l μ (θ t)) (𝓝[<] T) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hn.const_div_atTop (g + l * W ^ 2))
    filter_upwards [Ioo_mem_nhdsLT hu.2] with t ht
    have ht' : t ∈ Ioo s T := ⟨hu.1.trans ht.1, ht.2⟩
    have h1 : 0 < N t / m := (by positivity : 0 < 2 * g).trans (hns ht')
    have h2 := hmo.force_eq hm hr ht'
    have h3 : l * sin (θ t) * ω t ^ 2 ≤ l * W ^ 2 := by
      have h4 : ω t ^ 2 ≤ W ^ 2 := sq_le_sq' (abs_le.1 (hW t ht)).1 (abs_le.1 (hW t ht)).2
      calc l * sin (θ t) * ω t ^ 2 ≤ l * 1 * W ^ 2 := by
            gcongr
            exact sin_le_one _
        _ = l * W ^ 2 := by ring
    have h5 : 0 ≤ l * sin (θ t) * ω t ^ 2 :=
      mul_nonneg (mul_pos hl (hsin t ht')).le (sq_nonneg _)
    rw [Real.norm_eq_abs, le_div_iff₀ h1, ← abs_of_pos h1, ← abs_mul, mul_comm, h2, abs_le]
    have h6 : 0 ≤ l * W ^ 2 := by positivity
    constructor <;> linarith
  obtain ⟨θs, hθs, hT⟩ := exists_tendsto_of_monotone_deriv hs.2 hmo.angle hω
    fun t ht ↦ ⟨(hmo.acute t ht).1.le, (hmo.acute t ht).2.le⟩
  have hbs : contactCoeff r l μ θs = 0 :=
    tendsto_nhds_unique ((hasDerivAt_contactCoeff r l μ θs).continuousAt.tendsto.comp hT) hb0
  have h₀ : 0 < θs := by
    refine lt_of_le_of_ne hθs.1 fun h0 ↦ ?_
    rw [← h0, contactCoeff] at hbs
    norm_num at hbs
    linarith
  have h₁ : θs < π / 2 := by
    refine lt_of_le_of_ne hθs.2 fun h0 ↦ ?_
    rw [h0, contactCoeff] at hbs
    norm_num at hbs
  refine ⟨θs, h₀, h₁, ?_, hT⟩
  rw [contactCoeff_eq hr hl h₀ h₁] at hbs
  linarith [(mul_eq_zero.1 hbs).resolve_left (contactCoeff_factor_pos hr hl h₀ h₁).ne']

/-- **Divergence of the contact force.** The normal force of a sliding motion can tend to infinity
exactly when the friction coefficient is larger than `μCrit r l`. -/
theorem forceDiverges_iff (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) :
    ForceDiverges m r l g μ ↔ μCrit r l < μ := by
  refine ⟨?_, forceDiverges_of_μCrit_lt hm hr hl hg⟩
  rintro ⟨θ, ω, v, N, t₀, T, ht₀, h, hN⟩
  obtain ⟨θs, h₀, h₁, hμ, hT⟩ := h.reaches_of_tendsto_atTop hm hr hl hg ht₀ hN
  exact μCrit_lt_of_reachesThreshold hm hr hl hg ⟨θ, ω, v, N, t₀, T, θs, ht₀, h, h₀, h₁, hμ, hT⟩

theorem rod_forceDiverges_iff (hm : 0 < m) (hl : 0 < l) (hg : 0 < g) :
    ForceDiverges m (rodRadius l) l g μ ↔ 8 / (3 * √3) < μ := by
  rw [forceDiverges_iff hm (by unfold rodRadius; positivity) hl hg, μCrit_rod hl]

end LeanPainleve
