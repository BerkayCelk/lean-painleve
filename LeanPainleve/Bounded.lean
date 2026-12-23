import LeanPainleve.Force

/-!
# Sliding motions have a limit, and their force is bounded for `μ ≤ μCrit`

On a bounded time interval the angular velocity of a sliding motion is bounded, so the angle has a
limit at the end of the interval. For `μ ≤ μCrit` this limit is not a threshold angle, and the normal
force stays bounded.
-/

namespace LeanPainleve

open Real Set Filter Topology

variable {m r l g μ : ℝ} {θ ω v N : ℝ → ℝ} {t₀ T : ℝ}

/-- A function that does not increase while it exceeds `W` stays below `W` or its initial value. -/
theorem le_max_of_deriv_nonpos {f f' : ℝ → ℝ} {a b W : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hW : ∀ t ∈ Icc a b, W < f t → f' t ≤ 0) :
    f b ≤ max (f a) W := by
  by_contra! hcon
  have hcont : ContinuousOn f (Icc a b) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨S, hS⟩ : ∃ S, S = {t ∈ Icc a b | f t ≤ max (f a) W} := ⟨_, rfl⟩
  have hclosed : IsClosed S := hS ▸ hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : S.Nonempty := ⟨a, hS ▸ ⟨⟨le_rfl, hab⟩, le_max_left _ _⟩⟩
  have hbdd : BddAbove S := ⟨b, fun t ht ↦ by rw [hS] at ht; exact ht.1.2⟩
  have hx := hclosed.csSup_mem hne hbdd
  generalize hx' : sSup S = x at hx
  rw [hS] at hx
  obtain ⟨hx, hfx⟩ := hx
  have hxb : x < b := lt_of_le_of_ne hx.2 fun h ↦ by rw [h] at hfx; linarith
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
  have hanti : AntitoneOn f (Icc x b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x b) (hcont.mono hsub) (fun t ht ↦ ?_)
      fun t ht ↦ ?_ <;> rw [interior_Icc] at ht
    · exact (hf t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · have ht' := hsub (Ioo_subset_Icc_self ht)
      rw [(hf t ht').deriv]
      refine hW t ht' ?_
      by_contra! hle
      have : t ≤ x := hx' ▸ le_csSup hbdd (hS ▸ ⟨ht', hle.trans (le_max_right _ _)⟩)
      exact this.not_gt ht.1
  exact ((hanti ⟨le_rfl, hxb.le⟩ ⟨hxb.le, le_rfl⟩ hxb.le).trans hfx).not_gt hcon

/-- The angular velocity of a sliding motion is bounded near the end of a bounded interval. -/
theorem SlidingMotion.exists_abs_ω_le (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m)
    (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) {u : ℝ} (hu : u ∈ Ioo t₀ T) :
    ∃ W, ∀ t ∈ Ico u T, |ω t| ≤ W := by
  have hsub : Ico u T ⊆ Ioo t₀ T := fun t ht ↦ ⟨hu.1.trans_le ht.1, ht.2⟩
  have hsin (t) (ht : t ∈ Ioo t₀ T) := sin_pos_of_acute (h.acute t ht).1 (h.acute t ht).2
  have hcos (t) (ht : t ∈ Ioo t₀ T) := cos_pos_of_acute (h.acute t ht).1 (h.acute t ht).2
  have hc : 0 < l / r ^ 2 := by positivity
  -- the angular velocity decreases at a bounded rate
  have hlow (t) (ht : t ∈ Ioo t₀ T) :
      -(l / r ^ 2 * (1 + |μ|) * g) ≤ spin r l μ (θ t) * (N t / m) := by
    have hn := h.normal_nonneg hm ht
    obtain hs | hs := le_or_gt 0 (spin r l μ (θ t))
    · have : 0 ≤ l / r ^ 2 * (1 + |μ|) * g := by positivity
      linarith [mul_nonneg hs hn]
    · have h1 : μ * sin (θ t) - cos (θ t) < 0 := by
        rw [spin] at hs
        by_contra! h0
        exact (mul_nonneg hc.le h0).not_gt hs
      have h2 : 1 ≤ contactCoeff r l μ (θ t) := by
        rw [contactCoeff]
        have : 0 ≤ l ^ 2 / r ^ 2 * (cos (θ t) * (cos (θ t) - μ * sin (θ t))) :=
          mul_nonneg (by positivity) (mul_nonneg (hcos t ht).le (by linarith))
        linarith
      have h3 : N t / m ≤ g := by
        have h4 := h.force_eq hm hr ht
        have h5 : 0 ≤ l * sin (θ t) * ω t ^ 2 :=
          mul_nonneg (mul_pos hl (hsin t ht)).le (sq_nonneg _)
        nlinarith
      have h4 : -(1 + |μ|) ≤ μ * sin (θ t) - cos (θ t) := by
        have h5 : |μ * sin (θ t)| ≤ |μ| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
        linarith [(abs_le.1 h5).1, cos_le_one (θ t)]
      have h5 : -(l / r ^ 2 * (1 + |μ|)) ≤ spin r l μ (θ t) := by
        rw [spin, ← mul_neg]
        gcongr
      nlinarith
  -- it is bounded from above, because the contact point keeps sliding
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, ∀ t ∈ Ico u T, ω t ≤ W₁ := by
    obtain hμ | hμ := le_or_gt μ 0
    · refine ⟨max (ω u) 0, fun t ht ↦ le_max_of_deriv_nonpos ht.1
        (fun x hx ↦ h.hasDerivAt_ω hm hr (hsub ⟨hx.1, hx.2.trans_lt ht.2⟩)) fun x hx _ ↦ ?_⟩
      have hx' := hsub ⟨hx.1, hx.2.trans_lt ht.2⟩
      refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc.le ?_)
        (h.normal_nonneg hm hx')
      linarith [mul_nonpos_of_nonpos_of_nonneg hμ (hsin x hx').le, hcos x hx']
    · have hcm : MonotoneOn (fun t ↦ v t - l * sin (θ t) * ω t) (Ioo t₀ T) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioo t₀ T)
          (continuousOn_of_hasDerivAt fun t ht ↦ h.hasDerivAt_centre hm ht)
          (fun t ht ↦ ?_) fun t ht ↦ ?_ <;> rw [interior_Ioo] at ht
        · exact (h.hasDerivAt_centre hm ht).differentiableAt.differentiableWithinAt
        · rw [(h.hasDerivAt_centre hm ht).deriv]
          exact mul_nonneg hμ.le (h.normal_nonneg hm ht)
      obtain ⟨A, hA⟩ : ∃ A, A = |v u - l * sin (θ u) * ω u| := ⟨_, rfl⟩
      have hA₀ : 0 ≤ A := hA ▸ abs_nonneg _
      refine ⟨max (ω u) (A * (1 + μ) / l), fun t ht ↦ le_max_of_deriv_nonpos ht.1
        (fun x hx ↦ h.hasDerivAt_ω hm hr (hsub ⟨hx.1, hx.2.trans_lt ht.2⟩)) fun x hx hWx ↦ ?_⟩
      have hx' := hsub ⟨hx.1, hx.2.trans_lt ht.2⟩
      by_contra! hcon
      have h1 : 0 < spin r l μ (θ x) := by
        by_contra! h0
        exact (mul_nonpos_of_nonpos_of_nonneg h0 (h.normal_nonneg hm hx')).not_gt hcon
      have h2 : cos (θ x) < μ * sin (θ x) := by
        rw [spin] at h1
        linarith [(mul_pos_iff_of_pos_left hc).1 h1]
      -- the angle is bounded away from zero, since `sin θ + cos θ ≥ 1`
      have h3 : 1 ≤ (1 + μ) * sin (θ x) := by
        have h4 := sin_sq_add_cos_sq (θ x)
        nlinarith [mul_pos (hsin x hx') (hcos x hx'), hsin x hx', hcos x hx']
      have h4 := hcm hu hx' hx.1
      have h5 := h.sliding x hx'
      simp only at h4
      have h6 : l * sin (θ x) * ω x ≤ A := by
        rw [hA]
        linarith [neg_abs_le (v u - l * sin (θ u) * ω u)]
      have h7 : 0 < ω x := lt_of_le_of_lt (by positivity) hWx
      have h8 : l * ω x ≤ A * (1 + μ) := by
        calc l * ω x = l * ω x * 1 := by ring
          _ ≤ l * ω x * ((1 + μ) * sin (θ x)) := by gcongr
          _ = l * sin (θ x) * ω x * (1 + μ) := by ring
          _ ≤ A * (1 + μ) := by gcongr
      rw [div_lt_iff₀ hl] at hWx
      linarith
  obtain ⟨c, hc'⟩ : ∃ c, c = l / r ^ 2 * (1 + |μ|) * g := ⟨_, rfl⟩
  rw [← hc'] at hlow
  have hc₀ : 0 ≤ c := by rw [hc']; positivity
  refine ⟨max W₁ (-ω u + c * (T - u)), fun t ht ↦ abs_le'.2
    ⟨le_max_of_le_left (hW₁ t ht), le_max_of_le_right ?_⟩⟩
  have hd (x) (hx : x ∈ Ioo t₀ T) := (h.hasDerivAt_ω hm hr hx).add ((hasDerivAt_id' x).const_mul c)
  have hmono : MonotoneOn (fun x ↦ ω x + c * x) (Ioo t₀ T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo t₀ T) (continuousOn_of_hasDerivAt hd)
      (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> rw [interior_Ioo] at hx
    · exact (hd x hx).differentiableAt.differentiableWithinAt
    · refine (hd x hx).deriv.symm ▸ ?_
      linarith [hlow x hx]
  have h1 := hmono hu (hsub ht) ht.1
  have h2 : c * t ≤ c * T := by
    have := ht.2.le
    gcongr
  simp only at h1
  linarith

/-- The angle of a sliding motion has a limit at the end of a bounded time interval. -/
theorem SlidingMotion.exists_tendsto (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m)
    (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) (ht₀ : t₀ < T) :
    ∃ θs ∈ Icc 0 (π / 2), Tendsto θ (𝓝[<] T) (𝓝 θs) := by
  obtain ⟨u, hu⟩ := nonempty_Ioo.2 ht₀
  obtain ⟨W, hW⟩ := h.exists_abs_ω_le hm hr hl hg hu
  have hsub : Ioo u T ⊆ Ioo t₀ T := Ioo_subset_Ioo_left hu.1.le
  have hd (x) (hx : x ∈ Ioo u T) := (h.angle x (hsub hx)).add ((hasDerivAt_id' x).const_mul W)
  have hW₀ : 0 ≤ W := (abs_nonneg _).trans (hW u ⟨le_rfl, hu.2⟩)
  have hmono : MonotoneOn (fun x ↦ θ x + W * x) (Ioo u T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo u T) (continuousOn_of_hasDerivAt hd)
      (fun x hx ↦ ?_) fun x hx ↦ ?_ <;> rw [interior_Ioo] at hx
    · exact (hd x hx).differentiableAt.differentiableWithinAt
    · refine (hd x hx).deriv.symm ▸ ?_
      linarith [(abs_le.1 (hW x (Ioo_subset_Ico_self hx))).1]
  have h1 := hmono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hu.2)
    ⟨π / 2 + W * T, by
      rintro _ ⟨x, hx, rfl⟩
      have h2 := (h.acute x (hsub hx)).2.le
      have h3 := hx.2.le
      simp only
      gcongr⟩
  have h2 : Tendsto (fun x ↦ W * x) (𝓝[<] T) (𝓝 (W * T)) :=
    ((continuous_const_mul W).tendsto T).mono_left nhdsWithin_le_nhds
  have h3 := h1.sub h2
  simp only [add_sub_cancel_right] at h3
  refine ⟨_, isClosed_Icc.mem_of_tendsto h3 ?_, h3⟩
  filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht using ⟨(h.acute t ht).1.le, (h.acute t ht).2.le⟩

/-- **For `μ ≤ μCrit` the normal force of every sliding motion stays bounded** up to the end of a
bounded time interval. -/
theorem SlidingMotion.force_bounded (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m)
    (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) (ht₀ : t₀ < T) (hμc : μ ≤ μCrit r l) :
    ∃ M, ∀ᶠ t in 𝓝[<] T, N t ≤ M := by
  obtain ⟨θs, hθs, hT⟩ := h.exists_tendsto hm hr hl hg ht₀
  have hb : contactCoeff r l μ θs ≠ 0 := by
    intro hbs
    have h₀ : 0 < θs := by
      refine lt_of_le_of_ne hθs.1 fun h0 ↦ ?_
      rw [← h0, contactCoeff] at hbs
      norm_num at hbs
      have : 0 ≤ l ^ 2 / r ^ 2 := by positivity
      linarith
    have h₁ : θs < π / 2 := by
      refine lt_of_le_of_ne hθs.2 fun h0 ↦ ?_
      rw [h0, contactCoeff] at hbs
      norm_num at hbs
    rw [contactCoeff_eq hr hl h₀ h₁] at hbs
    have hμ : μP r l θs = μ := by
      linarith [(mul_eq_zero.1 hbs).resolve_left (contactCoeff_factor_pos hr hl h₀ h₁).ne']
    exact (μCrit_lt_of_reachesThreshold hm hr hl hg
      ⟨θ, ω, v, N, t₀, T, θs, ht₀, h, h₀, h₁, hμ, hT⟩).not_ge hμc
  obtain ⟨u, hu⟩ := nonempty_Ioo.2 ht₀
  obtain ⟨W, hW⟩ := h.exists_abs_ω_le hm hr hl hg hu
  have hβ : 0 < |contactCoeff r l μ θs| / 2 := by positivity
  have hbT : Tendsto (fun t ↦ |contactCoeff r l μ (θ t)|) (𝓝[<] T) (𝓝 |contactCoeff r l μ θs|) :=
    ((hasDerivAt_contactCoeff r l μ θs).continuousAt.tendsto.comp hT).abs
  refine ⟨m * ((g + l * W ^ 2) / (|contactCoeff r l μ θs| / 2)), ?_⟩
  filter_upwards [hbT.eventually_const_lt (half_lt_self (abs_pos.2 hb)), Ioo_mem_nhdsLT hu.2]
    with t hbt ht
  have ht' : t ∈ Ioo t₀ T := ⟨hu.1.trans ht.1, ht.2⟩
  have hn := h.normal_nonneg hm ht'
  have hs := sin_pos_of_acute (h.acute t ht').1 (h.acute t ht').2
  have hWt := abs_le.1 (hW t (Ioo_subset_Ico_self ht))
  have h1 : N t / m * |contactCoeff r l μ (θ t)| ≤ g + l * W ^ 2 := by
    rw [← abs_of_nonneg hn, ← abs_mul, h.force_eq hm hr ht', abs_le]
    have h2 : 0 ≤ l * sin (θ t) * ω t ^ 2 := by positivity
    have h3 : l * sin (θ t) * ω t ^ 2 ≤ l * 1 * W ^ 2 := by
      have : ω t ^ 2 ≤ W ^ 2 := sq_le_sq' hWt.1 hWt.2
      gcongr
      exact sin_le_one _
    have h4 : 0 ≤ l * W ^ 2 := by positivity
    constructor <;> linarith
  have h2 : N t / m ≤ (g + l * W ^ 2) / (|contactCoeff r l μ θs| / 2) := by
    rw [le_div_iff₀ hβ]
    exact (mul_le_mul_of_nonneg_left hbt.le hn).trans h1
  calc N t = m * (N t / m) := by field_simp
    _ ≤ _ := by gcongr

end LeanPainleve
