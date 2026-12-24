import LeanPainleve.Analysis

/-!
# Solutions that run into a singular state

The equation `x' = W₁ x + (b x / P x) • W₂ x` is singular where `P` vanishes. In the new time `τ`
with `dt = P dτ` it becomes `x' = P x • W₁ x + b x • W₂ x`, which is regular, and the states with
`P = b = 0` are its equilibria. Close to an equilibrium that attracts `P` faster than `b`, the
solutions converge while `-b / P` tends to infinity. The original time stays bounded.
-/

namespace LeanPainleve

open Real Set Filter Topology Metric
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded Lipschitz vector field has solutions for all times. -/
theorem exists_global_flow [CompleteSpace F] {V : F → F} {K L : ℝ≥0} (hl : LipschitzWith K V)
    (hb : ∀ x, ‖V x‖ ≤ L) (x : F) :
    ∃ γ : ℝ → F, γ 0 = x ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  have h (n : ℕ) : ∃ γ : ℝ → F, γ 0 = x ∧
      ∀ t ∈ Ioo (-(n + 1 : ℝ)) (n + 1), HasDerivAt γ (V (γ t)) t := by
    have hn := n.cast_nonneg (α := ℝ)
    have h0 : (0 : ℝ) ∈ Icc (-(n + 1 : ℝ)) (n + 1) := ⟨by linarith, by linarith⟩
    have hP : IsPicardLindelof (fun _ ↦ V) (⟨0, h0⟩ : Icc (-(n + 1 : ℝ)) (n + 1)) x
        (L * (n + 1)) 0 L K :=
      .of_time_independent (fun y _ ↦ hb y) hl.lipschitzOnWith (by simp)
    obtain ⟨γ, h1, h2⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨γ, h1, fun t ht ↦ (h2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose γ h0 hγ using h
  have heq {m n : ℕ} (hmn : m ≤ n) : EqOn (γ m) (γ n) (Ioo (-(m + 1 : ℝ)) (m + 1)) := by
    have hc : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm := m.cast_nonneg (α := ℝ)
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ V) (s := fun _ ↦ univ) (K := K) (t₀ := 0)
      (fun _ _ ↦ hl.lipschitzOnWith) ⟨by linarith, by linarith⟩ (fun t ht ↦ ⟨hγ m t ht, mem_univ _⟩)
      (fun t ht ↦ ⟨hγ n t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩) ?_
    rw [h0, h0]
  refine ⟨fun t ↦ γ ⌈|t|⌉₊ t, by simp [h0], fun t ↦ ?_⟩
  have ht : t ∈ Ioo (-((⌈|t|⌉₊ : ℝ) + 1)) (⌈|t|⌉₊ + 1) := by
    rw [mem_Ioo, ← abs_lt]
    linarith [Nat.le_ceil |t|]
  refine (hγ _ t ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  have hs' : s ∈ Ioo (-((⌈|s|⌉₊ : ℝ) + 1)) (⌈|s|⌉₊ + 1) := by
    rw [mem_Ioo, ← abs_lt]
    linarith [Nat.le_ceil |s|]
  rcases le_total ⌈|s|⌉₊ ⌈|t|⌉₊ with h | h
  · exact heq h hs'
  · exact (heq h hs).symm

/-- `w' ≥ q w` and `w 0 > 0` imply `w > 0` at all later times. -/
theorem pos_of_linear_ineq {q w w' : ℝ → ℝ} (hq : Continuous q) (hw : ∀ x, HasDerivAt w (w' x) x)
    (hle : ∀ x, 0 ≤ x → q x * w x ≤ w' x) (h0 : 0 < w 0) {x : ℝ} (hx : 0 ≤ x) : 0 < w x := by
  have hP (x) : HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, q y) (q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  generalize (fun x ↦ ∫ y in (0 : ℝ)..x, q y) = P at hP
  have hd (x) : HasDerivAt (fun x ↦ exp (-P x) * w x) (exp (-P x) * (w' x - q x * w x)) x :=
    ((hP x).neg.exp.mul (hw x)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hmono : MonotoneOn (fun x ↦ exp (-P x) * w x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (exp_pos _).le (sub_nonneg.2 (hle x (le_of_lt hx)))
  have h1 := hmono self_mem_Ici hx hx
  have h2 : 0 < exp (-P 0) * w 0 := by positivity
  exact pos_of_mul_pos_right (h2.trans_le h1) (exp_pos _).le

/-- A bounded function with positive derivative on `[0, ∞)` has an inverse on a bounded interval. -/
theorem exists_inverse_atTop {τ τ' : ℝ → ℝ} (hd : ∀ x, HasDerivAt τ (τ' x) x)
    (hpos : ∀ x, 0 ≤ x → 0 < τ' x) {M : ℝ} (hM : ∀ x, 0 ≤ x → τ x ≤ M) (h0 : τ 0 = 0) :
    ∃ (T : ℝ) (σ : ℝ → ℝ), 0 < T ∧ (∀ t ∈ Ioo 0 T, 0 < σ t ∧ τ (σ t) = t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt σ (τ' (σ t))⁻¹ t) ∧ Tendsto σ (𝓝[<] T) atTop := by
  have hcont : Continuous τ := continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  have hmono : StrictMonoOn τ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact hpos x (le_of_lt hx)
  have hbdd : BddAbove (τ '' Ici 0) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sSup (τ '' Ici 0) := ⟨_, rfl⟩
  have hlt (x) (hx : 0 ≤ x) : τ x < T := by
    have hx' : x + 1 ∈ Ici (0 : ℝ) := by rw [mem_Ici]; linarith
    exact (hmono hx hx' (by linarith)).trans_le (hT ▸ le_csSup hbdd ⟨_, hx', rfl⟩)
  have hsurj (t) (ht : t ∈ Ioo 0 T) : ∃ x, 0 < x ∧ τ x = t := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hty⟩ := exists_lt_of_lt_csSup (nonempty_Ici.image τ) (hT ▸ ht.2)
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Ioo hy hcont.continuousOn ⟨by rw [h0]; exact ht.1, hty⟩
    exact ⟨x, hx.1, hxt⟩
  choose! σ hσ hτσ using hsurj
  have hστ (x) (hx : 0 < x) : τ x ∈ Ioo 0 T ∧ σ (τ x) = x := by
    have h1 : τ x ∈ Ioo 0 T := ⟨h0 ▸ hmono self_mem_Ici hx.le hx, hlt x hx.le⟩
    exact ⟨h1, hmono.injOn (hσ _ h1).le hx.le (hτσ _ h1)⟩
  have hσmono : StrictMonoOn σ (Ioo 0 T) := fun t ht t' ht' htt' ↦ by
    rw [← hmono.lt_iff_lt (hσ t ht).le (hσ t' ht').le, hτσ t ht, hτσ t' ht']
    exact htt'
  refine ⟨T, σ, h0 ▸ hlt 0 le_rfl, fun t ht ↦ ⟨hσ t ht, hτσ t ht⟩, fun t ht ↦ ?_, ?_⟩
  · have himg : σ '' Ioo 0 T ∈ 𝓝 (σ t) := mem_of_superset (Ioi_mem_nhds (hσ t ht))
      fun x hx ↦ ⟨τ x, (hστ x hx).1, (hστ x hx).2⟩
    have hnhds := Ioo_mem_nhds ht.1 ht.2
    refine HasDerivAt.of_local_left_inverse (hσmono.continuousAt_of_image_mem_nhds hnhds himg)
      (hd _) (hpos _ (hσ t ht).le).ne' ?_
    filter_upwards [hnhds] with u hu using hτσ u hu
  · refine tendsto_atTop.2 fun y ↦ ?_
    have hx : 0 < max y 1 := lt_max_of_lt_right one_pos
    filter_upwards [Ioo_mem_nhdsLT (hστ _ hx).1.2] with t ht
    have h1 := hσmono (hστ _ hx).1 ⟨(hστ _ hx).1.1.trans ht.1, ht.2⟩ ht.1
    rw [(hστ _ hx).2] at h1
    exact (le_max_left _ _).trans h1.le

theorem eventually_pos_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 0)
    (hpos : 0 < f') : ∀ᶠ s in 𝓝[>] 0, 0 < f s := by
  have h := hf.tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at h
  filter_upwards [h.eventually_const_lt hpos, self_mem_nhdsWithin] with s hs hs0
  exact pos_of_mul_pos_right hs (inv_pos.2 hs0).le

section Singular

variable {P b : F → ℝ} {W₁ W₂ : F → F} {x₀ : F}

/-- States close to `x₀` where `P > 0` and `-b / P` is large. -/
theorem exists_start (hP : DifferentiableAt ℝ P x₀) (hb : DifferentiableAt ℝ b x₀)
    (hP0 : P x₀ = 0) (hb0 : b x₀ = 0) {v₁ v₂ : F} (horth : fderiv ℝ P x₀ v₂ = 0)
    (h1 : fderiv ℝ P x₀ v₁ < 0) (h2 : fderiv ℝ b x₀ v₂ < 0) {κ : ℝ} (hκ : 0 < κ) {U : Set F}
    (hU : U ∈ 𝓝 x₀) : ∃ x ∈ U, 0 < P x ∧ P x < -κ * b x := by
  obtain ⟨η, h3, h4⟩ : ∃ η : ℝ, 0 < -κ * (fderiv ℝ b x₀ v₂ - η * fderiv ℝ b x₀ v₁) +
      η * fderiv ℝ P x₀ v₁ ∧ 0 < η := by
    have hc : Continuous fun η : ℝ ↦ -κ * (fderiv ℝ b x₀ v₂ - η * fderiv ℝ b x₀ v₁) +
      η * fderiv ℝ P x₀ v₁ := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h0 : 0 < -κ * (fderiv ℝ b x₀ v₂ - 0 * fderiv ℝ b x₀ v₁) + 0 * fderiv ℝ P x₀ v₁ := by
      nlinarith
    exact ((h.eventually_const_lt h0).and self_mem_nhdsWithin).exists
  obtain ⟨f, hf⟩ : ∃ f : ℝ → F, ∀ s, f s = x₀ + s • (v₂ - η • v₁) := ⟨_, fun _ ↦ rfl⟩
  have hf0 : f 0 = x₀ := by simp [hf]
  have hfd : HasDerivAt f (v₂ - η • v₁) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (v₂ - η • v₁)).const_add x₀
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (.of_forall hf)
  have hPf : HasDerivAt (fun s ↦ P (f s)) (fderiv ℝ P x₀ (v₂ - η • v₁)) 0 :=
    (hf0.symm ▸ hP.hasFDerivAt : HasFDerivAt P _ (f 0)).comp_hasDerivAt 0 hfd
  have hbf : HasDerivAt (fun s ↦ b (f s)) (fderiv ℝ b x₀ (v₂ - η • v₁)) 0 :=
    (hf0.symm ▸ hb.hasFDerivAt : HasFDerivAt b _ (f 0)).comp_hasDerivAt 0 hfd
  have e1 := eventually_pos_of_hasDerivAt hPf (by rw [hf0, hP0]) (by
    simp only [map_sub, map_smul, smul_eq_mul, horth]; nlinarith)
  have e2 := eventually_pos_of_hasDerivAt ((hbf.const_mul (-κ)).sub hPf)
    (by simp [hf0, hP0, hb0]) (by
    simp only [map_sub, map_smul, smul_eq_mul, horth]; linarith)
  have hft : Tendsto f (𝓝[>] 0) (𝓝 x₀) := by
    have := hfd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [hf0] at this
  obtain ⟨s, h5, h6, h7⟩ := (e1.and (e2.and (hft.eventually hU))).exists
  exact ⟨f s, h7, h5, sub_pos.1 h6⟩

/-- The regular equation in the new time: a solution that stays close to `x₀` for all `s ≥ 0`. -/
theorem exists_regular_flow [FiniteDimensional ℝ F] (hP : ContDiff ℝ 1 P) (hb : ContDiff ℝ 1 b)
    (hW₁ : ContDiff ℝ 1 W₁) (hW₂ : ContDiff ℝ 1 W₂) (horth : ∀ x, fderiv ℝ P x (W₂ x) = 0)
    (hP0 : P x₀ = 0) (hb0 : b x₀ = 0)
    (h1 : fderiv ℝ P x₀ (W₁ x₀) < fderiv ℝ b x₀ (W₂ x₀)) (h2 : fderiv ℝ b x₀ (W₂ x₀) < 0)
    {U : Set F} (hU : U ∈ 𝓝 x₀) :
    ∃ γ : ℝ → F, Continuous γ ∧ (∀ s, 0 ≤ s → γ s ∈ U ∧ 0 < P (γ s) ∧ b (γ s) < 0 ∧
        HasDerivAt γ (P (γ s) • W₁ (γ s) + b (γ s) • W₂ (γ s)) s) ∧
      Tendsto (fun s ↦ -b (γ s) / P (γ s)) atTop atTop ∧
      ∃ M, ∀ s, 0 ≤ s → ∫ y in (0 : ℝ)..s, P (γ y) ≤ M := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hP' := hP.differentiable (by norm_num)
  have hb' := hb.differentiable (by norm_num)
  -- the rates and their bounds close to `x₀`
  obtain ⟨α₁, hα₁⟩ : ∃ α : F → ℝ, ∀ x, α x = fderiv ℝ P x (W₁ x) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨α₂, hα₂⟩ : ∃ α : F → ℝ, ∀ x, α x = fderiv ℝ b x (W₁ x) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨α₃, hα₃⟩ : ∃ α : F → ℝ, ∀ x, α x = fderiv ℝ b x (W₂ x) := ⟨_, fun _ ↦ rfl⟩
  have c₁ : Continuous α₁ := by
    rw [funext hα₁]; exact (hP.continuous_fderiv (by norm_num)).clm_apply hW₁.continuous
  have c₂ : Continuous α₂ := by
    rw [funext hα₂]; exact (hb.continuous_fderiv (by norm_num)).clm_apply hW₁.continuous
  have c₃ : Continuous α₃ := by
    rw [funext hα₃]; exact (hb.continuous_fderiv (by norm_num)).clm_apply hW₂.continuous
  rw [← hα₁, ← hα₃] at h1
  rw [← hα₃] at h2
  obtain ⟨l, hl, hl'⟩ : ∃ l, 0 < l ∧ α₃ x₀ < -l := ⟨-α₃ x₀ / 2, by linarith, by linarith⟩
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ δ < α₃ x₀ - α₁ x₀ :=
    ⟨(α₃ x₀ - α₁ x₀) / 2, by linarith, by linarith⟩
  obtain ⟨C, hC, hC₂, hC₁', hC₂'⟩ : ∃ C, 0 < C ∧ |α₂ x₀| < C ∧ ‖W₁ x₀‖ < C ∧ ‖W₂ x₀‖ < C :=
    ⟨|α₂ x₀| + ‖W₁ x₀‖ + ‖W₂ x₀‖ + 1, by positivity,
      by linarith [norm_nonneg (W₁ x₀), norm_nonneg (W₂ x₀)],
      by linarith [abs_nonneg (α₂ x₀), norm_nonneg (W₂ x₀)],
      by linarith [abs_nonneg (α₂ x₀), norm_nonneg (W₁ x₀)]⟩
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ α₃ x < -l ∧ δ < α₃ x - α₁ x ∧ |α₂ x| < C ∧ ‖W₁ x‖ < C ∧
      ‖W₂ x‖ < C := by
    filter_upwards [hU, (c₃.tendsto x₀).eventually_lt_const hl',
      ((c₃.sub c₁).tendsto x₀).eventually_const_lt hδ', (c₂.abs.tendsto x₀).eventually_lt_const hC₂,
      (hW₁.continuous.norm.tendsto x₀).eventually_lt_const hC₁',
      (hW₂.continuous.norm.tendsto x₀).eventually_lt_const hC₂'] with x a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨κ, hκ, hκ1, hκl, hκδ⟩ : ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ κ * C ≤ l / 2 ∧ κ * C ≤ δ / 2 := by
    refine ⟨min 1 (min (l / 2 / C) (δ / 2 / C)), by positivity, min_le_left _ _, ?_, ?_⟩ <;>
      rw [← le_div_iff₀ hC]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  -- the starting point
  obtain ⟨x₁, hx₁, hPx₁, hbx₁⟩ := exists_start (U := {x | dist x x₀ + 4 * C / l * -b x < ρ / 2})
    (hP' x₀) (hb' x₀) hP0 hb0 (horth x₀) (by rw [← hα₁]; linarith) (by rw [← hα₃]; exact h2) hκ (by
      have hc : Continuous fun x ↦ dist x x₀ + 4 * C / l * -b x := by
        have := hb.continuous
        fun_prop
      exact (hc.tendsto x₀).eventually_lt_const (by simp [hb0, hρ]))
  rw [mem_ofPred_eq] at hx₁
  -- the vector field, cut off outside a ball
  let χ : ContDiffBump x₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hχ (x) : χ x = 0 ∨ 0 < χ x ∧ x ∈ ball x₀ ρ := by
    by_cases h : x ∈ Function.support χ
    · exact .inr ⟨lt_of_le_of_ne χ.nonneg (Ne.symm h), by rwa [χ.support_eq] at h⟩
    · exact .inl (Function.notMem_support.1 h)
  obtain ⟨V, hV⟩ : ∃ V : F → F, V = fun x ↦ χ x • (P x • W₁ x + b x • W₂ x) := ⟨_, rfl⟩
  have hVc : ContDiff ℝ 1 V := by
    rw [hV]; exact χ.contDiff.smul ((hP.smul hW₁).add (hb.smul hW₂))
  have hVs : HasCompactSupport V := by rw [hV]; exact χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hVc.lipschitzWith_of_hasCompactSupport hVs (by norm_num)
  obtain ⟨L, hL⟩ := hVs.exists_bound_of_continuous hVc.continuous
  obtain ⟨γ, hγ0, hγ⟩ := exists_global_flow (L := L.toNNReal) hK
    (fun x ↦ (hL x).trans (le_coe_toNNReal L)) x₁
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s ↦ (hγ s).continuousAt
  have dP (s) : HasDerivAt (fun s ↦ P (γ s)) (χ (γ s) * (P (γ s) * α₁ (γ s))) s := by
    refine ((hP' (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)).congr_deriv ?_
    simp only [hV, map_smul, map_add, smul_eq_mul, horth, hα₁]; ring
  have db (s) : HasDerivAt (fun s ↦ b (γ s))
      (χ (γ s) * (P (γ s) * α₂ (γ s) + b (γ s) * α₃ (γ s))) s := by
    refine ((hb' (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)).congr_deriv ?_
    simp only [hV, map_smul, map_add, smul_eq_mul, hα₂, hα₃]
  have hχc : Continuous fun s ↦ χ (γ s) := χ.continuous.comp hγc
  -- signs
  have sP (s) (hs : 0 ≤ s) : 0 < P (γ s) :=
    pos_of_linear_ineq (q := fun s ↦ χ (γ s) * α₁ (γ s)) (hχc.mul (c₁.comp hγc)) dP
      (fun s _ ↦ le_of_eq (by ring)) (by rwa [hγ0]) hs
  have sr (s) (hs : 0 ≤ s) : 0 < -κ * b (γ s) - P (γ s) := by
    refine pos_of_linear_ineq (q := fun s ↦ χ (γ s) * α₃ (γ s))
      (w := fun s ↦ -κ * b (γ s) - P (γ s)) (hχc.mul (c₃.comp hγc))
      (fun s ↦ ((db s).const_mul (-κ)).fun_sub (dP s)) (fun s hs ↦ ?_) (by simp only [hγ0]; linarith) hs
    rcases hχ (γ s) with h | ⟨h, hm⟩
    · simp [h]
    · obtain ⟨-, -, a3, a4, -, -⟩ := hball _ hm
      have a5 : κ * α₂ (γ s) ≤ κ * C := by gcongr; exact (le_abs_self _).trans a4.le
      have a6 : 0 ≤ χ (γ s) * (P (γ s) * (α₃ (γ s) - α₁ (γ s) - κ * α₂ (γ s))) :=
        mul_nonneg h.le (mul_nonneg (sP s hs).le (by linarith))
      linarith
  have sb (s) (hs : 0 ≤ s) : b (γ s) < 0 := by nlinarith [sP s hs, sr s hs]
  have sPb (s) (hs : 0 ≤ s) : P (γ s) ≤ -b (γ s) := by nlinarith [sr s hs, sb s hs]
  -- the solution stays in the inner ball
  have hin (s) (hs : 0 ≤ s) : γ s ∈ ball x₀ (ρ / 2) := by
    have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun s ↦ γ s - x₁) (f' := fun s ↦ V (γ s)) (a := 0) (b := s)
      (B := fun s ↦ 4 * C / l * (b (γ s) - b x₁))
      (B' := fun s ↦ 4 * C / l * (χ (γ s) * (P (γ s) * α₂ (γ s) + b (γ s) * α₃ (γ s))))
      (by fun_prop) (fun s _ ↦ ((hγ s).sub_const _).hasDerivWithinAt) (by simp [hγ0])
      (((hb.continuous.comp hγc).sub continuous_const).const_mul _).continuousOn
      (fun s _ ↦ (((db s).sub_const _).const_mul _).hasDerivWithinAt) (fun s hs ↦ ?_)
      (right_mem_Icc.2 hs)
    · rw [mem_ball]
      have h3 : 0 < 4 * C / l * -b (γ s) :=
        mul_pos (by positivity) (neg_pos.2 (sb s hs))
      have h4 := dist_triangle (γ s) x₁ x₀
      rw [dist_eq_norm (γ s) x₁] at h4
      linarith
    · have s1 := sP s hs.1
      have s2 := sb s hs.1
      have s3 := sPb s hs.1
      have s4 := sr s hs.1
      rcases hχ (γ s) with h | ⟨h, hm⟩
      · simp [hV, h]
      obtain ⟨-, a2, -, a4, a5, a6⟩ := hball _ hm
      have e1 : ‖P (γ s) • W₁ (γ s) + b (γ s) • W₂ (γ s)‖ ≤ 2 * C * -b (γ s) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_of_nonneg s1.le, norm_of_nonpos s2.le]
        nlinarith [mul_le_mul s3 a5.le (norm_nonneg _) (by linarith),
          mul_le_mul_of_nonneg_left a6.le (neg_nonneg.2 s2.le)]
      have e2 : l / 2 * -b (γ s) ≤ P (γ s) * α₂ (γ s) + b (γ s) * α₃ (γ s) := by
        have f1 : -(P (γ s) * C) ≤ P (γ s) * α₂ (γ s) := by
          have := (neg_abs_le (α₂ (γ s)))
          nlinarith
        have f2 : P (γ s) * C ≤ l / 2 * -b (γ s) := by nlinarith
        nlinarith
      have e3 : 2 * C * -b (γ s) = 4 * C / l * (l / 2 * -b (γ s)) := by field_simp; ring
      calc ‖V (γ s)‖ = χ (γ s) * ‖P (γ s) • W₁ (γ s) + b (γ s) • W₂ (γ s)‖ := by
            rw [hV, norm_smul, norm_of_nonneg h.le]
        _ ≤ χ (γ s) * (4 * C / l * (P (γ s) * α₂ (γ s) + b (γ s) * α₃ (γ s))) := by
            gcongr
            rw [e3] at e1
            exact e1.trans (by gcongr)
        _ = _ := by ring
  have hone (s) (hs : 0 ≤ s) : χ (γ s) = 1 :=
    χ.one_of_mem_closedBall (ball_subset_closedBall (hin s hs))
  have hbd (s) (hs : 0 ≤ s) := hball _ (ball_subset_ball (by linarith) (hin s hs))
  refine ⟨γ, hγc, fun s hs ↦ ⟨(hbd s hs).1, sP s hs, sb s hs, ?_⟩, ?_, P x₁ / l, fun s hs ↦ ?_⟩
  · have := hγ s
    rw [hV] at this
    simpa only [hone s hs, one_smul] using this
  · -- the quotient grows at least linearly
    have dN (s) (hs : 0 ≤ s) : HasDerivAt (fun s ↦ -b (γ s) / P (γ s) - C * s)
        (-α₂ (γ s) + -b (γ s) / P (γ s) * (α₃ (γ s) - α₁ (γ s)) - C) s := by
      have hp := (sP s hs).ne'
      refine (((db s).fun_neg.fun_div (dP s) hp).fun_sub ((hasDerivAt_id s).const_mul C)).congr_deriv ?_
      rw [hone s hs]
      field_simp
      ring
    have hmono : MonotoneOn (fun s ↦ -b (γ s) / P (γ s) - C * s) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs ↦ (dN s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (dN s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      have hs : 0 ≤ s := interior_subset hs
      rw [(dN s hs).deriv]
      obtain ⟨-, -, a3, a4, -, -⟩ := hbd s hs
      have hN : 1 / κ ≤ -b (γ s) / P (γ s) := by
        rw [div_le_div_iff₀ hκ (sP s hs)]
        linarith [sr s hs]
      have h3 : 2 * C ≤ 1 / κ * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
      have h4 : 1 / κ * δ ≤ -b (γ s) / P (γ s) * (α₃ (γ s) - α₁ (γ s)) := by
        gcongr
        exact (one_div_pos.2 hκ).le.trans hN
      linarith [(le_abs_self (α₂ (γ s))).trans a4.le]
    have hlin : Tendsto (fun s ↦ -b (γ 0) / P (γ 0) + C * s) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hC)
    refine tendsto_atTop_mono' _ ?_ hlin
    filter_upwards [eventually_ge_atTop 0] with s hs
    have := hmono self_mem_Ici hs hs
    simp only [mul_zero, sub_zero] at this
    linarith
  · -- the original time is bounded
    have hPc : Continuous fun s ↦ P (γ s) := hP.continuous.comp hγc
    have dI (s) : HasDerivAt (fun s ↦ (∫ y in (0 : ℝ)..s, P (γ y)) + P (γ s) / l)
        (P (γ s) + χ (γ s) * (P (γ s) * α₁ (γ s)) / l) s :=
      (intervalIntegral.integral_hasDerivAt_right (hPc.intervalIntegrable _ _)
        (hPc.stronglyMeasurableAtFilter _ _) hPc.continuousAt).add ((dP s).div_const l)
    have hanti : AntitoneOn (fun s ↦ (∫ y in (0 : ℝ)..s, P (γ y)) + P (γ s) / l) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (dI s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (dI s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      have hs : 0 ≤ s := interior_subset hs
      rw [(dI s).deriv, hone s hs, one_mul]
      obtain ⟨-, a2, a3, -, -, -⟩ := hbd s hs
      have h3 : P (γ s) * α₁ (γ s) / l ≤ -P (γ s) := by
        rw [div_le_iff₀ hl]
        nlinarith [sP s hs]
      linarith
    have := hanti self_mem_Ici hs hs
    simp only [intervalIntegral.integral_same, zero_add, hγ0] at this
    linarith [div_pos (sP s hs) hl]

/-- **Solutions that reach a singular state.** Let `P` and `b` vanish at `x₀`, and let `P` decrease
along `W₁` faster than `b` decreases along `W₂`. Then arbitrarily close to `x₀` there is a solution
of `x' = W₁ x - N • W₂ x` with `P x * N + b x = 0` whose multiplier `N` tends to infinity in finite
time. -/
theorem exists_singular_motion [FiniteDimensional ℝ F] (hP : ContDiff ℝ 1 P) (hb : ContDiff ℝ 1 b)
    (hW₁ : ContDiff ℝ 1 W₁) (hW₂ : ContDiff ℝ 1 W₂) (horth : ∀ x, fderiv ℝ P x (W₂ x) = 0)
    (hP0 : P x₀ = 0) (hb0 : b x₀ = 0)
    (h1 : fderiv ℝ P x₀ (W₁ x₀) < fderiv ℝ b x₀ (W₂ x₀)) (h2 : fderiv ℝ b x₀ (W₂ x₀) < 0)
    {U : Set F} (hU : U ∈ 𝓝 x₀) :
    ∃ (T : ℝ) (x : ℝ → F) (N : ℝ → ℝ), 0 < T ∧ (∀ t ∈ Ioo 0 T, x t ∈ U ∧ 0 < P (x t) ∧ 0 < N t ∧
        P (x t) * N t + b (x t) = 0 ∧ HasDerivAt x (W₁ (x t) - N t • W₂ (x t)) t) ∧
      Tendsto N (𝓝[<] T) atTop := by
  obtain ⟨γ, hγc, hγ, hN, M, hM⟩ := exists_regular_flow hP hb hW₁ hW₂ horth hP0 hb0 h1 h2 hU
  have hPc : Continuous fun s ↦ P (γ s) := hP.continuous.comp hγc
  obtain ⟨T, σ, hT, hσ, hσd, hσT⟩ := exists_inverse_atTop
    (τ := fun s ↦ ∫ y in (0 : ℝ)..s, P (γ y)) (τ' := fun s ↦ P (γ s))
    (fun s ↦ intervalIntegral.integral_hasDerivAt_right (hPc.intervalIntegrable _ _)
      (hPc.stronglyMeasurableAtFilter _ _) hPc.continuousAt)
    (fun s hs ↦ (hγ s hs).2.1) hM (by simp)
  refine ⟨T, fun t ↦ γ (σ t), fun t ↦ -b (γ (σ t)) / P (γ (σ t)), hT, fun t ht ↦ ?_, hN.comp hσT⟩
  obtain ⟨a1, a2, a3, a4⟩ := hγ (σ t) (hσ t ht).1.le
  refine ⟨a1, a2, div_pos (neg_pos.2 a3) a2, by field_simp; ring, ?_⟩
  refine (a4.scomp t (hσd t ht)).congr_deriv ?_
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ a2.ne', one_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

end Singular

end LeanPainleve
