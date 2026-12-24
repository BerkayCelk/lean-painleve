import LeanPainleve.SingularFlow

/-!
# Solutions that reach the singular set transversally

As in `LeanPainleve/SingularFlow.lean` let `x' = W₁ x - N • W₂ x` with `P x * N + b x = 0`. There the
derivative of `P` in the direction `W₂` was zero. Now let it be positive at a point `x₀` with
`P x₀ = 0` and `b x₀ < 0`. In the new time `s` with `dt = P ds` the equation is regular and its
solutions cross the set `P = 0` with nonzero speed. So all solutions that start close to `x₀` with
`P > 0` reach this set in finite time, and `N` grows like `1 / √(T - t)`. If the derivative is
negative, no solution with `P > 0` tends to `x₀`.
-/

namespace LeanPainleve

open Real Set Filter Topology Metric
open scoped NNReal

/-- A function with positive derivative on `(0, S)` has an inverse on the image. -/
theorem exists_inverse_Ioo {τ τ' : ℝ → ℝ} {S : ℝ} (hS : 0 < S) (hd : ∀ x, HasDerivAt τ (τ' x) x)
    (hpos : ∀ x ∈ Ioo 0 S, 0 < τ' x) (h0 : τ 0 = 0) :
    0 < τ S ∧ ∃ σ : ℝ → ℝ, (∀ t ∈ Ioo 0 (τ S), σ t ∈ Ioo 0 S ∧ τ (σ t) = t) ∧
      (∀ t ∈ Ioo 0 (τ S), HasDerivAt σ (τ' (σ t))⁻¹ t) ∧ Tendsto σ (𝓝[<] τ S) (𝓝[<] S) ∧
      Tendsto σ (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous τ := continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  have hmono : StrictMonoOn τ (Icc 0 S) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 S) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact hpos x hx
  have hl := left_mem_Icc.2 hS.le
  have hr := right_mem_Icc.2 hS.le
  have hsurj (t) (ht : t ∈ Ioo 0 (τ S)) : ∃ x, x ∈ Ioo 0 S ∧ τ x = t :=
    intermediate_value_Ioo hS.le hcont.continuousOn (by rwa [h0])
  choose! σ hσ hτσ using hsurj
  have hστ (x) (hx : x ∈ Ioo 0 S) : τ x ∈ Ioo 0 (τ S) ∧ σ (τ x) = x := by
    have hx' := Ioo_subset_Icc_self hx
    have h1 : τ x ∈ Ioo 0 (τ S) := ⟨h0 ▸ hmono hl hx' hx.1, hmono hx' hr hx.2⟩
    exact ⟨h1, hmono.injOn (Ioo_subset_Icc_self (hσ _ h1)) hx' (hτσ _ h1)⟩
  have hσmono : StrictMonoOn σ (Ioo 0 (τ S)) := fun t ht t' ht' htt' ↦ by
    rw [← hmono.lt_iff_lt (Ioo_subset_Icc_self (hσ t ht)) (Ioo_subset_Icc_self (hσ t' ht')),
      hτσ t ht, hτσ t' ht']
    exact htt'
  have hT : 0 < τ S := h0 ▸ hmono hl hr hS
  refine ⟨hT, σ, fun t ht ↦ ⟨hσ t ht, hτσ t ht⟩, fun t ht ↦ ?_, ?_, ?_⟩
  · have himg : σ '' Ioo 0 (τ S) ∈ 𝓝 (σ t) :=
      mem_of_superset (Ioo_mem_nhds (hσ t ht).1 (hσ t ht).2)
        fun x hx ↦ ⟨τ x, (hστ x hx).1, (hστ x hx).2⟩
    have hnhds := Ioo_mem_nhds ht.1 ht.2
    refine HasDerivAt.of_local_left_inverse (hσmono.continuousAt_of_image_mem_nhds hnhds himg)
      (hd _) (hpos _ (hσ t ht)).ne' ?_
    filter_upwards [hnhds] with u hu using hτσ u hu
  · refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩
    · have hx : max a (S / 2) ∈ Ioo 0 S :=
        ⟨lt_max_of_lt_right (by linarith), max_lt ha (by linarith)⟩
      filter_upwards [Ioo_mem_nhdsLT (hστ _ hx).1.2] with t ht
      have h1 := hσmono (hστ _ hx).1 ⟨(hστ _ hx).1.1.trans ht.1, ht.2⟩ ht.1
      rw [(hστ _ hx).2] at h1
      exact (le_max_left _ _).trans_lt h1
    · filter_upwards [Ioo_mem_nhdsLT hT] with t ht using (hσ t ht).2.trans ha
    · filter_upwards [Ioo_mem_nhdsLT hT] with t ht using (hσ t ht).2
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hT] with t ht using ha.trans (hσ t ht).1
    · have hx : min a (S / 2) ∈ Ioo 0 S :=
        ⟨lt_min ha (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
      filter_upwards [Ioo_mem_nhdsGT (hστ _ hx).1.1] with t ht
      have h1 := hσmono ⟨ht.1, ht.2.trans (hστ _ hx).1.2⟩ (hστ _ hx).1 ht.2
      rw [(hστ _ hx).2] at h1
      exact h1.trans_le (min_le_left _ _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P b : F → ℝ} {W₁ W₂ : F → F}
  {x₀ : F}

/-- The product of a vector field and a bump function is smooth if the field is smooth close to the
centre. -/
theorem contDiff_bump_smul [FiniteDimensional ℝ F] {V : F → F} {ρ : ℝ} (χ : ContDiffBump x₀)
    (hχ : χ.rOut < ρ) (hV : ∀ x ∈ ball x₀ ρ, ContDiffAt ℝ 1 V x) :
    ContDiff ℝ 1 fun x ↦ χ x • V x := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ ball x₀ ρ
  · exact χ.contDiff.contDiffAt.smul (hV x hx)
  · have h1 : x ∉ tsupport χ := by
      rw [χ.tsupport_eq, mem_closedBall]
      rw [mem_ball] at hx
      linarith
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h1] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- The regular equation in the new time crosses `P = 0`. -/
theorem exists_transversal_flow [FiniteDimensional ℝ F] (hP : ContDiffAt ℝ 1 P x₀)
    (hb : ContDiffAt ℝ 1 b x₀) (hW₁ : ContDiffAt ℝ 1 W₁ x₀) (hW₂ : ContDiffAt ℝ 1 W₂ x₀)
    (hP0 : P x₀ = 0) (hb0 : b x₀ < 0) (hα : 0 < fderiv ℝ P x₀ (W₂ x₀)) {U : Set F} (hU : U ∈ 𝓝 x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 x₀, ∀ x₁ ∈ V, 0 < P x₁ → ∃ (γ : ℝ → F) (S : ℝ), γ 0 = x₁ ∧ 0 < S ∧ Continuous γ ∧
      P (γ S) = 0 ∧ (∀ s ∈ Ioo 0 S, 0 < P (γ s) ∧ P (γ s) ≤ ε ∧ S ≤ 1) ∧
      ∀ s ∈ Icc 0 S, γ s ∈ U ∧ b (γ s) < 0 ∧ 0 < fderiv ℝ P (γ s) (W₂ (γ s)) ∧
        ContDiffAt ℝ 1 P (γ s) ∧ ContDiffAt ℝ 1 b (γ s) ∧ ContDiffAt ℝ 1 W₁ (γ s) ∧
        ContDiffAt ℝ 1 W₂ (γ s) ∧
        HasDerivAt γ (P (γ s) • W₁ (γ s) + b (γ s) • W₂ (γ s)) s := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have dcont {f : F → F} {x : F} (h1 : ContDiffAt ℝ 1 P x) (hf : ContDiffAt ℝ 1 f x) :
      ContinuousAt (fun x ↦ fderiv ℝ P x (f x)) x :=
    (h1.continuousAt_fderiv (by norm_num)).clm_apply hf.continuousAt
  obtain ⟨c, hc, hc'⟩ : ∃ c, 0 < c ∧ b x₀ * fderiv ℝ P x₀ (W₂ x₀) < -c :=
    ⟨-(b x₀ * fderiv ℝ P x₀ (W₂ x₀)) / 2, by nlinarith, by nlinarith⟩
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ b x < 0 ∧ 0 < fderiv ℝ P x (W₂ x) ∧
      P x * fderiv ℝ P x (W₁ x) + b x * fderiv ℝ P x (W₂ x) < -c ∧ ContDiffAt ℝ 1 P x ∧
      ContDiffAt ℝ 1 b x ∧ ContDiffAt ℝ 1 W₁ x ∧ ContDiffAt ℝ 1 W₂ x := by
    filter_upwards [hU, hb.continuousAt.eventually_lt_const hb0,
      (dcont hP hW₂).eventually_const_lt hα,
      ((hP.continuousAt.mul (dcont hP hW₁)).add
        (hb.continuousAt.mul (dcont hP hW₂))).eventually_lt_const
          (show P x₀ * fderiv ℝ P x₀ (W₁ x₀) + b x₀ * fderiv ℝ P x₀ (W₂ x₀) < -c by
            rw [hP0]; linarith),
      hP.eventually (by simp), hb.eventually (by simp), hW₁.eventually (by simp),
      hW₂.eventually (by simp)] with x a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let χ : ContDiffBump x₀ := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  obtain ⟨V, hV⟩ : ∃ V : F → F, V = fun x ↦ χ x • (P x • W₁ x + b x • W₂ x) := ⟨_, rfl⟩
  have hVc : ContDiff ℝ 1 V := by
    rw [hV]
    refine contDiff_bump_smul χ (show ρ / 2 < ρ by linarith) fun x hx ↦ ?_
    obtain ⟨-, -, -, -, a5, a6, a7, a8⟩ := hball x hx
    exact (a5.smul a7).add (a6.smul a8)
  have hVs : HasCompactSupport V := by rw [hV]; exact χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hVc.lipschitzWith_of_hasCompactSupport hVs (by norm_num)
  obtain ⟨L, hL⟩ := hVs.exists_bound_of_continuous hVc.continuous
  obtain ⟨L', hL0, hL'⟩ : ∃ L', 0 < L' ∧ ∀ x, ‖V x‖ ≤ L' :=
    ⟨max L 1, by positivity, fun x ↦ (hL x).trans (le_max_left _ _)⟩
  obtain ⟨s₀, hs₀, hs₀1, hs₀L⟩ : ∃ s₀, 0 < s₀ ∧ s₀ ≤ 1 ∧ L' * s₀ ≤ ρ / 8 :=
    ⟨min 1 (ρ / 8 / L'), by positivity, min_le_left _ _, by
      calc L' * min 1 (ρ / 8 / L') ≤ L' * (ρ / 8 / L') := by gcongr; exact min_le_right _ _
        _ = ρ / 8 := by field_simp⟩
  refine ⟨ball x₀ (ρ / 8) ∩ {x | P x < min ε (c * s₀)}, inter_mem (ball_mem_nhds _ (by positivity))
    (hP.continuousAt.eventually_lt_const (by rw [hP0]; positivity)), fun x₁ hx₁ hPx₁ ↦ ?_⟩
  obtain ⟨hx₁, hx₁'⟩ := hx₁
  rw [mem_ofPred_eq, lt_min_iff] at hx₁'
  obtain ⟨γ, hγ0, hγ⟩ := exists_global_flow (L := L'.toNNReal) hK
    (fun x ↦ (hL' x).trans (le_coe_toNNReal L')) x₁
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s ↦ (hγ s).continuousAt
  have hin (s) (hs : s ∈ Icc 0 s₀) : γ s ∈ ball x₀ (ρ / 4) := by
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (f' := fun s ↦ V (γ s))
      (a := 0) (b := s₀) (C := L') (fun s _ ↦ (hγ s).hasDerivWithinAt) (fun s _ ↦ hL' _) s hs
    rw [hγ0, sub_zero, ← dist_eq_norm] at h1
    have h2 : L' * s ≤ L' * s₀ := by gcongr; exact hs.2
    rw [mem_ball] at hx₁ ⊢
    linarith [dist_triangle (γ s) x₁ x₀]
  have hd (s) (hs : s ∈ Icc 0 s₀) := hball _ (ball_subset_ball (by linarith) (hin s hs))
  have hγ' (s) (hs : s ∈ Icc 0 s₀) :
      HasDerivAt γ (P (γ s) • W₁ (γ s) + b (γ s) • W₂ (γ s)) s := by
    have h1 := hγ s
    rw [hV] at h1
    dsimp only at h1
    rwa [χ.one_of_mem_closedBall (ball_subset_closedBall (hin s hs)), one_smul] at h1
  have dP (s) (hs : s ∈ Icc 0 s₀) : HasDerivAt (fun s ↦ P (γ s))
      (P (γ s) * fderiv ℝ P (γ s) (W₁ (γ s)) + b (γ s) * fderiv ℝ P (γ s) (W₂ (γ s))) s := by
    obtain ⟨-, -, -, -, a5, -⟩ := hd s hs
    refine ((a5.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hγ' s hs)).congr_deriv ?_
    simp only [map_add, map_smul, smul_eq_mul]
  have hPc : ContinuousOn (fun s ↦ P (γ s)) (Icc 0 s₀) :=
    fun s hs ↦ (dP s hs).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun s ↦ P (γ s) + c * s) (Icc 0 s₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hPc.add (by fun_prop)) fun s hs ↦ ?_
    have hs := interior_subset hs
    rw [((dP s hs).fun_add ((hasDerivAt_id' s).const_mul c)).deriv]
    linarith [(hd s hs).2.2.2.1]
  have h0 : (0 : ℝ) ∈ Icc 0 s₀ := left_mem_Icc.2 hs₀.le
  have hneg : P (γ s₀) < 0 := by
    have := hanti h0 (right_mem_Icc.2 hs₀.le) hs₀
    simp only [hγ0] at this
    linarith [hx₁'.2]
  obtain ⟨S, hS, hPS⟩ := intermediate_value_Ioo' hs₀.le hPc ⟨hneg, by simpa only [hγ0] using hPx₁⟩
  refine ⟨γ, S, hγ0, hS.1, hγc, hPS, fun s hs ↦ ⟨?_, ?_, hS.2.le.trans hs₀1⟩, fun s hs ↦ ?_⟩
  · have := hanti ⟨hs.1.le, (hs.2.trans hS.2).le⟩ ⟨hS.1.le, hS.2.le⟩ hs.2
    simp only [hPS] at this
    nlinarith [hs.2]
  · have := hanti h0 ⟨hs.1.le, (hs.2.trans hS.2).le⟩ hs.1
    simp only [hγ0] at this
    nlinarith [hs.1, hx₁'.1]
  · have hs' : s ∈ Icc 0 s₀ := ⟨hs.1, hs.2.trans hS.2.le⟩
    obtain ⟨a1, a2, a3, -, a5, a6, a7, a8⟩ := hd s hs'
    exact ⟨a1, a2, a3, a5, a6, a7, a8, hγ' s hs'⟩

/-- **Transversal arrival at the singular set.** Let `P x₀ = 0`, `b x₀ < 0`, and let `P` increase in
the direction `W₂` at `x₀`. All solutions of `x' = W₁ x - N • W₂ x`, `P x * N + b x = 0` that start close
to `x₀` with `P > 0` reach the set `P = 0` in a short time `T`. There `N` tends to infinity like
`1 / √(T - t)`, with an explicit factor. -/
theorem exists_transversal_motion [FiniteDimensional ℝ F] (hP : ContDiffAt ℝ 1 P x₀)
    (hb : ContDiffAt ℝ 1 b x₀) (hW₁ : ContDiffAt ℝ 1 W₁ x₀) (hW₂ : ContDiffAt ℝ 1 W₂ x₀)
    (hP0 : P x₀ = 0) (hb0 : b x₀ < 0) (hα : 0 < fderiv ℝ P x₀ (W₂ x₀)) {U : Set F} (hU : U ∈ 𝓝 x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 x₀, ∀ x₁ ∈ V, 0 < P x₁ → ∃ (T : ℝ) (x : ℝ → F) (N : ℝ → ℝ) (x₂ : F), 0 < T ∧ T ≤ ε ∧
      (∀ t ∈ Ioo 0 T, x t ∈ U ∧ 0 < P (x t) ∧ 0 < N t ∧ P (x t) * N t + b (x t) = 0 ∧
        HasDerivAt x (W₁ (x t) - N t • W₂ (x t)) t) ∧
      Tendsto x (𝓝[>] 0) (𝓝 x₁) ∧ Tendsto x (𝓝[<] T) (𝓝 x₂) ∧ x₂ ∈ U ∧ P x₂ = 0 ∧ b x₂ < 0 ∧
      Tendsto N (𝓝[<] T) atTop ∧
      Tendsto (fun t ↦ N t * √(T - t)) (𝓝[<] T)
        (𝓝 √(-b x₂ / (2 * fderiv ℝ P x₂ (W₂ x₂)))) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨V, hV, key⟩ := exists_transversal_flow hP hb hW₁ hW₂ hP0 hb0 hα hU hε
  refine ⟨V, hV, fun x₁ hx₁ hPx₁ ↦ ?_⟩
  obtain ⟨γ, S, hγ0, hS, hγc, hPS, hpos, hγ⟩ := key x₁ hx₁ hPx₁
  -- a continuous function that equals `P ∘ γ` on `[0, S]`
  obtain ⟨p, hpc, hp⟩ : ∃ p : ℝ → ℝ, Continuous p ∧ ∀ s ∈ Icc 0 S, p s = P (γ s) := by
    have h1 : ContinuousOn (fun s ↦ P (γ s)) (Icc 0 S) := fun s hs ↦
      ((hγ s hs).2.2.2.1.continuousAt.comp hγc.continuousAt).continuousWithinAt
    exact ⟨IccExtend hS.le ((Icc 0 S).domRestrict fun s ↦ P (γ s)),
      (continuousOn_iff_continuous_domRestrict.1 h1).Icc_extend',
      fun s hs ↦ by rw [IccExtend_of_mem _ _ hs]; rfl⟩
  have hp' (s) (hs : s ∈ Ioo 0 S) : 0 < p s := by
    rw [hp s (Ioo_subset_Icc_self hs)]; exact (hpos s hs).1
  have hτd (s) : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..s, p y) (p s) s :=
    intervalIntegral.integral_hasDerivAt_right (hpc.intervalIntegrable _ _)
      (hpc.stronglyMeasurableAtFilter _ _) hpc.continuousAt
  obtain ⟨hT, σ, hσ, hσd, hσT, hσ0⟩ := exists_inverse_Ioo hS hτd hp' (by simp)
  have hTε : ∫ y in (0 : ℝ)..S, p y ≤ ε := by
    have h1 : ‖∫ y in (0 : ℝ)..S, p y‖ ≤ ε * |S - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume S] with s hs hs'
      rw [uIoc_of_le hS.le] at hs'
      have hs' : s ∈ Ioo 0 S := ⟨hs'.1, lt_of_le_of_ne hs'.2 hs⟩
      rw [norm_eq_abs, abs_of_pos (hp' s hs'), hp s (Ioo_subset_Icc_self hs')]
      exact (hpos s hs').2.1
    obtain ⟨s, hs⟩ := nonempty_Ioo.2 hS
    have h2 := (hpos s hs).2.2
    rw [sub_zero, abs_of_pos hS] at h1
    exact (le_abs_self _).trans (h1.trans (by nlinarith))
  generalize hTeq : ∫ y in (0 : ℝ)..S, p y = T at *
  have hSmem : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hγ S hSmem
  have hσT' : Tendsto σ (𝓝[<] T) (𝓝 S) := hσT.mono_right nhdsWithin_le_nhds
  have hsq : Tendsto (fun s ↦ -b (γ s) * √((T - ∫ y in (0 : ℝ)..s, p y) / p s ^ 2)) (𝓝[<] S)
      (𝓝 √(-b (γ S) / (2 * fderiv ℝ P (γ S) (W₂ (γ S))))) := by
    obtain ⟨p', hp'd⟩ : ∃ p' : ℝ → ℝ, ∀ s, p' s =
      P (γ s) * fderiv ℝ P (γ s) (W₁ (γ s)) + b (γ s) * fderiv ℝ P (γ s) (W₂ (γ s)) :=
      ⟨_, fun _ ↦ rfl⟩
    have dp (s) (hs : s ∈ Ioo 0 S) : HasDerivAt p (p' s) s := by
      obtain ⟨-, -, -, a4, -, -, -, a8⟩ := hγ s (Ioo_subset_Icc_self hs)
      have h1 := ((a4.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s a8)
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
        exact hp y (Ioo_subset_Icc_self hy)
      · rw [hp'd]; simp only [map_add, map_smul, smul_eq_mul]
    have hp'c : Tendsto p' (𝓝[<] S) (𝓝 (b (γ S) * fderiv ℝ P (γ S) (W₂ (γ S)))) := by
      have hc {f : F → F} (hf : ContDiffAt ℝ 1 f (γ S)) :
          ContinuousAt (fun s ↦ fderiv ℝ P (γ s) (f (γ s))) S :=
        ((b4.continuousAt_fderiv (by norm_num)).clm_apply hf.continuousAt).comp hγc.continuousAt
      have h1 : ContinuousAt p' S := by
        rw [funext hp'd]
        exact ((b4.continuousAt.comp hγc.continuousAt).mul (hc b6)).add
          ((b5.continuousAt.comp hγc.continuousAt).mul (hc b7))
      have h2 : p' S = b (γ S) * fderiv ℝ P (γ S) (W₂ (γ S)) := by rw [hp'd, hPS]; ring
      rw [← h2]
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have hκ : b (γ S) * fderiv ℝ P (γ S) (W₂ (γ S)) < 0 := mul_neg_of_neg_of_pos b2 b3
    have hIoo : ∀ᶠ s in 𝓝[<] S, s ∈ Ioo 0 S := Ioo_mem_nhdsLT hS
    have hpS : p S = 0 := by rw [hp S hSmem, hPS]
    have h3 : Tendsto (fun s ↦ (T - ∫ y in (0 : ℝ)..s, p y) / p s ^ 2) (𝓝[<] S)
        (𝓝 (-1 / (2 * (b (γ S) * fderiv ℝ P (γ S) (W₂ (γ S)))))) := by
      refine HasDerivAt.lhopital_zero_nhdsLT (f' := fun s ↦ -p s) (g' := fun s ↦ 2 * p s * p' s)
        (.of_forall fun s ↦ (hτd s).const_sub T) ?_ ?_ ?_ ?_ ?_
      · filter_upwards [hIoo] with s hs
        exact ((dp s hs).fun_pow 2).congr_deriv (by norm_num)
      · filter_upwards [hIoo, hp'c.eventually_lt_const hκ] with s hs hs'
        exact mul_ne_zero (mul_ne_zero two_ne_zero (hp' s hs).ne') hs'.ne
      · have h4 := ((hτd S).continuousAt.tendsto.const_sub T).mono_left
          (nhdsWithin_le_nhds (s := Iio S))
        rwa [hTeq, sub_self] at h4
      · have h4 := ((hpc.tendsto S).pow 2).mono_left (nhdsWithin_le_nhds (s := Iio S))
        rwa [hpS, zero_pow two_ne_zero] at h4
      · refine (tendsto_const_nhds.div (hp'c.const_mul 2)
          (mul_ne_zero two_ne_zero hκ.ne)).congr' ?_
        filter_upwards [hIoo, hp'c.eventually_lt_const hκ] with s hs hs'
        have := (hp' s hs).ne'
        have := hs'.ne
        simp only [Pi.div_apply]
        field_simp
    have h5 : √(-b (γ S) / (2 * fderiv ℝ P (γ S) (W₂ (γ S)))) =
        -b (γ S) * √(-1 / (2 * (b (γ S) * fderiv ℝ P (γ S) (W₂ (γ S))))) := by
      have h6 : 0 ≤ -b (γ S) := by linarith
      conv_rhs => rw [← sqrt_sq h6, ← sqrt_mul (sq_nonneg _)]
      congr 1
      have := b2.ne
      have := b3.ne'
      field_simp
    rw [h5]
    exact ((b5.continuousAt.comp hγc.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).neg.mul
      h3.sqrt
  have hform (t) (ht : t ∈ Ioo 0 T) : -b (γ (σ t)) / P (γ (σ t)) * √(T - t) =
      -b (γ (σ t)) * √((T - ∫ y in (0 : ℝ)..σ t, p y) / p (σ t) ^ 2) := by
    rw [(hσ t ht).2, sqrt_div (by linarith [ht.2]), sqrt_sq (hp' _ (hσ t ht).1).le,
      hp _ (Ioo_subset_Icc_self (hσ t ht).1)]
    ring
  refine ⟨T, fun t ↦ γ (σ t), fun t ↦ -b (γ (σ t)) / P (γ (σ t)), γ S, hT, hTε, fun t ht ↦ ?_, ?_,
    (hγc.tendsto S).comp hσT', b1, hPS, b2, ?_, ?_⟩
  · have hs := (hσ t ht).1
    obtain ⟨a1, a2, -, -, -, -, -, a8⟩ := hγ (σ t) (Ioo_subset_Icc_self hs)
    have hP1 := (hpos _ hs).1
    refine ⟨a1, hP1, div_pos (by linarith) hP1, by field_simp; ring, ?_⟩
    refine (a8.scomp t (hσd t ht)).congr_deriv ?_
    rw [hp _ (Ioo_subset_Icc_self hs), smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hP1.ne',
      one_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  · have := (hγc.tendsto 0).comp hσ0
    rwa [hγ0] at this
  · have h1 : Tendsto (fun t ↦ -b (γ (σ t))) (𝓝[<] T) (𝓝 (-b (γ S))) :=
      ((b5.continuousAt.comp hγc.continuousAt).tendsto.comp hσT').neg
    have h2 : Tendsto (fun t ↦ P (γ (σ t))) (𝓝[<] T) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (b4.continuousAt.comp hγc.continuousAt).tendsto.comp hσT'
        rwa [Function.comp_apply, hPS] at this
      · filter_upwards [Ioo_mem_nhdsLT hT] with t ht using (hpos _ (hσ t ht).1).1
    have h3 : 0 < -b (γ S) := by linarith
    exact (h1.pos_mul_atTop h3 h2.inv_tendsto_nhdsGT_zero).congr fun t ↦ (div_eq_mul_inv _ _).symm
  · refine (hsq.comp hσT).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact (hform t ht).symm

/-- **Repelling singular set.** Let `P x₀ = 0`, `b x₀ < 0`, and let `P` decrease in the direction
`W₂` at `x₀`. No solution with `P > 0` tends to `x₀` in finite time. -/
theorem not_tendsto_of_neg (hP : ContDiffAt ℝ 1 P x₀) (hb : ContinuousAt b x₀)
    (hW₁ : ContinuousAt W₁ x₀) (hW₂ : ContinuousAt W₂ x₀) (hP0 : P x₀ = 0) (hb0 : b x₀ < 0)
    (hα : fderiv ℝ P x₀ (W₂ x₀) < 0) {x : ℝ → F} {N : ℝ → ℝ} {t₀ T : ℝ} (hT : t₀ < T)
    (hx : ∀ t ∈ Ioo t₀ T, 0 < P (x t) ∧ P (x t) * N t + b (x t) = 0 ∧
      HasDerivAt x (W₁ (x t) - N t • W₂ (x t)) t) : ¬ Tendsto x (𝓝[<] T) (𝓝 x₀) := by
  intro hlim
  have dcont {f : F → F} (hf : ContinuousAt f x₀) :
      ContinuousAt (fun x ↦ fderiv ℝ P x (f x)) x₀ :=
    (hP.continuousAt_fderiv (by norm_num)).clm_apply hf
  have hev : ∀ᶠ y in 𝓝 x₀, 0 < P y * fderiv ℝ P y (W₁ y) + b y * fderiv ℝ P y (W₂ y) ∧
      ContDiffAt ℝ 1 P y :=
    (((hP.continuousAt.mul (dcont hW₁)).add (hb.mul (dcont hW₂))).eventually_const_lt
      (show 0 < P x₀ * fderiv ℝ P x₀ (W₁ x₀) + b x₀ * fderiv ℝ P x₀ (W₂ x₀) by
        rw [hP0]; nlinarith)).and (hP.eventually (by simp))
  obtain ⟨t₁, ht₁, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (inter_mem (hlim.eventually hev) (Ioo_mem_nhdsLT hT))
  have hd (t) (ht : t ∈ Ioo t₁ T) : HasDerivAt (fun t ↦ P (x t) ^ 2)
      (2 * (P (x t) * fderiv ℝ P (x t) (W₁ (x t)) + b (x t) * fderiv ℝ P (x t) (W₂ (x t)))) t := by
    obtain ⟨⟨-, h2⟩, h3⟩ := h1 ht
    obtain ⟨-, h4, h5⟩ := hx t h3
    refine (((h2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h5).fun_pow
      2).congr_deriv ?_
    simp only [map_sub, map_smul, smul_eq_mul, Function.comp_apply]
    norm_num
    linear_combination (-2 * fderiv ℝ P (x t) (W₂ (x t))) * h4
  have hmono : MonotoneOn (fun t ↦ P (x t) ^ 2) (Ioo t₁ T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht := interior_subset ht
    rw [(hd t ht).deriv]
    linarith [(h1 ht).1.1]
  obtain ⟨t₂, ht₂⟩ := nonempty_Ioo.2 (show t₁ < T from ht₁)
  have h6 : 0 < P (x t₂) ^ 2 := pow_pos (hx t₂ (h1 ht₂).2).1 2
  have h7 : Tendsto (fun t ↦ P (x t) ^ 2) (𝓝[<] T) (𝓝 0) := by
    have := (hP.continuousAt.tendsto.comp hlim).pow 2
    rwa [hP0, zero_pow two_ne_zero] at this
  refine h6.not_ge (ge_of_tendsto h7 ?_)
  filter_upwards [Ioo_mem_nhdsLT ht₂.2] with t ht
  exact hmono ht₂ ⟨ht₂.1.trans ht.1, ht.2⟩ ht.1.le

end LeanPainleve
