import LeanPainleve.CriticalGeneral

/-!
# Reaching a singular state with a bounded force

`exists_singular_motion` treats states with `P = b = 0` where `P` decreases faster than `b`; the
multiplier `N = -b / P` then tends to infinity. Here `b` decreases faster. If the drift of `b` has
the right sign, `N` is attracted by a positive value `N₀`, and all solutions that start close to the
state with `P > 0` and `N` close to `N₀` reach a state with `P = b = 0` in finite time while `N`
stays close to `N₀`. So the coefficient of the normal force can vanish during a slip motion although
the force stays bounded.
-/

namespace LeanPainleve

open Real Set Filter Topology Metric
open scoped NNReal

section Singular

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P b : F → ℝ} {W₁ W₂ : F → F}
  {x₀ : F}

/-- The regular equation in the new time `s`, `dt = P ds`. -/
theorem exists_finite_flow [FiniteDimensional ℝ F] (hP : ContDiff ℝ 1 P) (hb : ContDiff ℝ 1 b)
    (hW₁ : ContDiff ℝ 1 W₁) (hW₂ : ContDiff ℝ 1 W₂) (horth : ∀ x, fderiv ℝ P x (W₂ x) = 0)
    (h1 : fderiv ℝ b x₀ (W₂ x₀) < fderiv ℝ P x₀ (W₁ x₀)) (h2 : fderiv ℝ P x₀ (W₁ x₀) < 0)
    {N₀ : ℝ} (hN₀ : fderiv ℝ b x₀ (W₁ x₀) =
      N₀ * (fderiv ℝ b x₀ (W₂ x₀) - fderiv ℝ P x₀ (W₁ x₀))) {ε : ℝ} (hε : 0 < ε)
    {U : Set F} (hU : U ∈ 𝓝 x₀) (hP0 : P x₀ = 0) :
    ∃ V ∈ 𝓝 x₀, ∀ x₁ ∈ V, 0 < P x₁ → (N₀ - ε) * P x₁ < -b x₁ → -b x₁ < (N₀ + ε) * P x₁ →
      ∃ γ : ℝ → F, γ 0 = x₁ ∧ Continuous γ ∧ (∀ s, 0 ≤ s → γ s ∈ U ∧ 0 < P (γ s) ∧
        (N₀ - ε) * P (γ s) < -b (γ s) ∧ -b (γ s) < (N₀ + ε) * P (γ s) ∧
        HasDerivAt γ (P (γ s) • W₁ (γ s) + b (γ s) • W₂ (γ s)) s) ∧
      Tendsto (fun s ↦ P (γ s)) atTop (𝓝 0) ∧
      ∃ M, ∀ s, 0 ≤ s → ∫ y in (0 : ℝ)..s, P (γ y) ≤ M := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hP' := hP.differentiable (by norm_num)
  have hb' := hb.differentiable (by norm_num)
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
  rw [← hα₁] at h2
  rw [← hα₁, ← hα₂, ← hα₃] at hN₀
  obtain ⟨l, hl, hl'⟩ : ∃ l, 0 < l ∧ α₁ x₀ < -l := ⟨-α₁ x₀ / 2, by linarith, by linarith⟩
  obtain ⟨C, hC, hC₁, hC₂⟩ : ∃ C, 0 < C ∧ ‖W₁ x₀‖ < C ∧ ‖W₂ x₀‖ < C :=
    ⟨‖W₁ x₀‖ + ‖W₂ x₀‖ + 1, by positivity, by linarith [norm_nonneg (W₂ x₀)],
      by linarith [norm_nonneg (W₁ x₀)]⟩
  obtain ⟨D, hD, hDC⟩ : ∃ D, 0 < D ∧ D = C * (1 + (|N₀| + ε)) := ⟨_, by positivity, rfl⟩
  have hpos : 0 < ε * (α₁ x₀ - α₃ x₀) := mul_pos hε (by linarith)
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ α₁ x < -l ∧ 0 < α₂ x + (N₀ + ε) * (α₁ x - α₃ x) ∧
      α₂ x + (N₀ - ε) * (α₁ x - α₃ x) < 0 ∧ ‖W₁ x‖ < C ∧ ‖W₂ x‖ < C := by
    filter_upwards [hU, (c₁.tendsto x₀).eventually_lt_const hl',
      ((c₂.add (continuous_const.mul (c₁.sub c₃))).tendsto x₀).eventually_const_lt
        (show 0 < α₂ x₀ + (N₀ + ε) * (α₁ x₀ - α₃ x₀) by rw [hN₀]; linarith),
      ((c₂.add (continuous_const.mul (c₁.sub c₃))).tendsto x₀).eventually_lt_const
        (show α₂ x₀ + (N₀ - ε) * (α₁ x₀ - α₃ x₀) < 0 by rw [hN₀]; linarith),
      (hW₁.continuous.norm.tendsto x₀).eventually_lt_const hC₁,
      (hW₂.continuous.norm.tendsto x₀).eventually_lt_const hC₂] with x a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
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
  refine ⟨{x | dist x x₀ + D / l * P x < ρ / 2}, ?_, fun x₁ hx₁ hPx₁ hlo hhi ↦ ?_⟩
  · have hc : Continuous fun x ↦ dist x x₀ + D / l * P x := by
      have := hP.continuous
      fun_prop
    exact (hc.tendsto x₀).eventually_lt_const (by simp [hP0, hρ])
  rw [mem_ofPred_eq] at hx₁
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
  have hq : Continuous fun s ↦ χ (γ s) * α₃ (γ s) := hχc.mul (c₃.comp hγc)
  -- signs
  have sP (s) (hs : 0 ≤ s) : 0 < P (γ s) :=
    pos_of_linear_ineq (q := fun s ↦ χ (γ s) * α₁ (γ s)) (hχc.mul (c₁.comp hγc)) dP
      (fun s _ ↦ le_of_eq (by ring)) (by rwa [hγ0]) hs
  have shi (s) (hs : 0 ≤ s) : 0 < b (γ s) + (N₀ + ε) * P (γ s) := by
    refine pos_of_linear_ineq (w := fun s ↦ b (γ s) + (N₀ + ε) * P (γ s)) hq
      (fun s ↦ (db s).fun_add ((dP s).const_mul _)) (fun s hs ↦ ?_)
      (by simp only [hγ0]; linarith) hs
    rcases hχ (γ s) with h | ⟨h, hm⟩
    · simp [h]
    · obtain ⟨-, -, a3, -, -, -⟩ := hball _ hm
      linarith [mul_nonneg h.le (mul_nonneg (sP s hs).le a3.le)]
  have slo (s) (hs : 0 ≤ s) : 0 < -b (γ s) - (N₀ - ε) * P (γ s) := by
    refine pos_of_linear_ineq (w := fun s ↦ -b (γ s) - (N₀ - ε) * P (γ s)) hq
      (fun s ↦ (db s).fun_neg.fun_sub ((dP s).const_mul _)) (fun s hs ↦ ?_)
      (by simp only [hγ0]; linarith) hs
    rcases hχ (γ s) with h | ⟨h, hm⟩
    · simp [h]
    · obtain ⟨-, -, -, a4, -, -⟩ := hball _ hm
      linarith [mul_nonneg h.le (mul_nonneg (sP s hs).le (neg_nonneg.2 a4.le))]
  have sb (s) (hs : 0 ≤ s) : |b (γ s)| ≤ (|N₀| + ε) * P (γ s) := by
    have e1 := sP s hs
    have e2 := mul_le_mul_of_nonneg_right (le_abs_self N₀) e1.le
    have e3 := mul_le_mul_of_nonneg_right (neg_abs_le N₀) e1.le
    rw [abs_le]
    constructor <;> nlinarith [shi s hs, slo s hs]
  -- the solution stays in the inner ball
  have hin (s) (hs : 0 ≤ s) : γ s ∈ ball x₀ (ρ / 2) := by
    have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun s ↦ γ s - x₁) (f' := fun s ↦ V (γ s)) (a := 0) (b := s)
      (B := fun s ↦ D / l * (P x₁ - P (γ s)))
      (B' := fun s ↦ D / l * -(χ (γ s) * (P (γ s) * α₁ (γ s))))
      (by fun_prop) (fun s _ ↦ ((hγ s).sub_const _).hasDerivWithinAt) (by simp [hγ0])
      ((continuous_const.sub (hP.continuous.comp hγc)).const_mul _).continuousOn
      (fun s _ ↦ (((dP s).const_sub _).const_mul _).hasDerivWithinAt) (fun s hs ↦ ?_)
      (right_mem_Icc.2 hs)
    · rw [mem_ball]
      have h3 : 0 < D / l * P (γ s) := mul_pos (by positivity) (sP s hs)
      have h4 := dist_triangle (γ s) x₁ x₀
      rw [dist_eq_norm (γ s) x₁] at h4
      linarith
    · have s1 := sP s hs.1
      rcases hχ (γ s) with h | ⟨h, hm⟩
      · simp [hV, h]
      obtain ⟨-, a2, -, -, a5, a6⟩ := hball _ hm
      have e1 : ‖P (γ s) • W₁ (γ s) + b (γ s) • W₂ (γ s)‖ ≤ D * P (γ s) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_of_nonneg s1.le, norm_eq_abs, hDC]
        have e3 := mul_le_mul_of_nonneg_left a5.le s1.le
        have e4 := mul_le_mul (sb s hs.1) a6.le (norm_nonneg _) (by positivity)
        linarith
      have e2 : D * P (γ s) ≤ D / l * -(P (γ s) * α₁ (γ s)) := by
        have e5 : P (γ s) * l ≤ -(P (γ s) * α₁ (γ s)) := by nlinarith
        calc D * P (γ s) = D / l * (P (γ s) * l) := by field_simp
          _ ≤ _ := by gcongr
      calc ‖V (γ s)‖ = χ (γ s) * ‖P (γ s) • W₁ (γ s) + b (γ s) • W₂ (γ s)‖ := by
            rw [hV, norm_smul, norm_of_nonneg h.le]
        _ ≤ χ (γ s) * (D / l * -(P (γ s) * α₁ (γ s))) := by
            gcongr
            exact e1.trans e2
        _ = _ := by ring
  have hone (s) (hs : 0 ≤ s) : χ (γ s) = 1 :=
    χ.one_of_mem_closedBall (ball_subset_closedBall (hin s hs))
  have hbd (s) (hs : 0 ≤ s) := hball _ (ball_subset_ball (by linarith) (hin s hs))
  refine ⟨γ, hγ0, hγc, fun s hs ↦ ⟨(hbd s hs).1, sP s hs, by linarith [slo s hs],
    by linarith [shi s hs], ?_⟩, ?_, P x₁ / l, fun s hs ↦ ?_⟩
  · have := hγ s
    rw [hV] at this
    simpa only [hone s hs, one_smul] using this
  · -- `P` decays
    have dE (s) : HasDerivAt (fun s ↦ P (γ s) * (1 + l * s))
        (χ (γ s) * (P (γ s) * α₁ (γ s)) * (1 + l * s) + P (γ s) * l) s := by
      have h3 : HasDerivAt (fun s ↦ 1 + l * s) l s := by
        simpa using ((hasDerivAt_id s).const_mul l).const_add 1
      exact (dP s).fun_mul h3
    have hanti : AntitoneOn (fun s ↦ P (γ s) * (1 + l * s)) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ ↦ (dE s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (dE s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      have hs : 0 ≤ s := interior_subset hs
      rw [(dE s).deriv, hone s hs, one_mul]
      obtain ⟨-, a2, -, -, -, -⟩ := hbd s hs
      have e1 := sP s hs
      have e2 : P (γ s) * α₁ (γ s) * (1 + l * s) ≤ P (γ s) * -l * (1 + l * s) := by gcongr
      nlinarith [mul_nonneg (mul_nonneg e1.le hl.le) (mul_nonneg hl.le hs)]
    have hlin : Tendsto (fun s ↦ 1 + l * s) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hl)
    refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := P x₁)).div_atTop hlin)
    · filter_upwards [eventually_ge_atTop 0] with s hs using (sP s hs).le
    · filter_upwards [eventually_ge_atTop 0] with s hs
      have h3 := hanti self_mem_Ici hs hs
      simp only [hγ0, mul_zero, add_zero, mul_one] at h3
      rwa [le_div_iff₀ (by positivity)]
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
      obtain ⟨-, a2, -, -, -, -⟩ := hbd s hs
      have h3 : P (γ s) * α₁ (γ s) / l ≤ -P (γ s) := by
        rw [div_le_iff₀ hl]
        nlinarith [sP s hs]
      linarith
    have := hanti self_mem_Ici hs hs
    simp only [intervalIntegral.integral_same, zero_add, hγ0] at this
    linarith [div_pos (sP s hs) hl]

/-- **Solutions that reach a singular state with a bounded multiplier.** Let `P` and `b` vanish at
`x₀`, let `b` decrease along `W₂` faster than `P` along `W₁`, and let `N₀` be the equilibrium value
of the multiplier. Every solution of `x' = W₁ x - N • W₂ x`, `P x * N + b x = 0` that starts close
to `x₀` with `P > 0` and `N` close to `N₀` converges in finite time to a state with `P = b = 0`, and
`N` stays close to `N₀`. -/
theorem exists_finite_motion [FiniteDimensional ℝ F] (hP : ContDiff ℝ 1 P) (hb : ContDiff ℝ 1 b)
    (hW₁ : ContDiff ℝ 1 W₁) (hW₂ : ContDiff ℝ 1 W₂) (horth : ∀ x, fderiv ℝ P x (W₂ x) = 0)
    (hP0 : P x₀ = 0)
    (h1 : fderiv ℝ b x₀ (W₂ x₀) < fderiv ℝ P x₀ (W₁ x₀)) (h2 : fderiv ℝ P x₀ (W₁ x₀) < 0)
    {N₀ : ℝ} (hN₀ : fderiv ℝ b x₀ (W₁ x₀) =
      N₀ * (fderiv ℝ b x₀ (W₂ x₀) - fderiv ℝ P x₀ (W₁ x₀))) {ε : ℝ} (hε : 0 < ε)
    {U : Set F} (hU : U ∈ 𝓝 x₀) :
    ∃ V ∈ 𝓝 x₀, ∀ x₁ ∈ V, 0 < P x₁ → |-b x₁ / P x₁ - N₀| < ε →
      ∃ (T : ℝ) (x : ℝ → F) (N : ℝ → ℝ), 0 < T ∧ (∀ t ∈ Ioo 0 T, x t ∈ U ∧ 0 < P (x t) ∧
        |N t - N₀| < ε ∧ P (x t) * N t + b (x t) = 0 ∧
        HasDerivAt x (W₁ (x t) - N t • W₂ (x t)) t) ∧ Tendsto x (𝓝[>] 0) (𝓝 x₁) ∧
      ∃ x₂, Tendsto x (𝓝[<] T) (𝓝 x₂) ∧ P x₂ = 0 ∧ b x₂ = 0 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨C, hC⟩ : ∃ C, ‖W₁ x₀‖ < C ∧ ‖W₂ x₀‖ < C :=
    ⟨‖W₁ x₀‖ + ‖W₂ x₀‖ + 1, by linarith [norm_nonneg (W₂ x₀)], by linarith [norm_nonneg (W₁ x₀)]⟩
  have hU' : U ∩ {x | ‖W₁ x‖ < C ∧ ‖W₂ x‖ < C} ∈ 𝓝 x₀ :=
    inter_mem hU (((hW₁.continuous.norm.tendsto x₀).eventually_lt_const hC.1).and
      ((hW₂.continuous.norm.tendsto x₀).eventually_lt_const hC.2))
  obtain ⟨V, hV, key⟩ := exists_finite_flow hP hb hW₁ hW₂ horth h1 h2 hN₀ hε hU' hP0
  refine ⟨V, hV, fun x₁ hx₁ hPx₁ hN₁ ↦ ?_⟩
  obtain ⟨hN₁, hN₁'⟩ := abs_lt.1 hN₁
  obtain ⟨γ, hγ0, hγc, hγ, hPlim, M, hM⟩ := key x₁ hx₁ hPx₁
    ((lt_div_iff₀ hPx₁).1 (by linarith)) ((div_lt_iff₀ hPx₁).1 (by linarith))
  have hPc : Continuous fun s ↦ P (γ s) := hP.continuous.comp hγc
  have hτd (s) : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..s, P (γ y)) (P (γ s)) s :=
    intervalIntegral.integral_hasDerivAt_right (hPc.intervalIntegrable _ _)
      (hPc.stronglyMeasurableAtFilter _ _) hPc.continuousAt
  obtain ⟨T, σ, hT, hσ, hσd, hσT⟩ :=
    exists_inverse_atTop hτd (fun s hs ↦ (hγ s hs).2.1) hM (by simp)
  have hx (t) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun t ↦ γ (σ t))
      (W₁ (γ (σ t)) - (-b (γ (σ t)) / P (γ (σ t))) • W₂ (γ (σ t))) t := by
    obtain ⟨-, a2, -, -, a5⟩ := hγ (σ t) (hσ t ht).1.le
    refine (a5.scomp t (hσd t ht)).congr_deriv ?_
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ a2.ne', one_smul, sub_eq_add_neg,
      ← neg_smul]
    congr 2
    field_simp
  have hN (t) (ht : t ∈ Ioo 0 T) : |-b (γ (σ t)) / P (γ (σ t)) - N₀| < ε := by
    obtain ⟨-, a2, a3, a4, -⟩ := hγ (σ t) (hσ t ht).1.le
    rw [abs_lt]
    constructor
    · linarith [(lt_div_iff₀ a2).2 a3]
    · linarith [(div_lt_iff₀ a2).2 a4]
  refine ⟨T, fun t ↦ γ (σ t), fun t ↦ -b (γ (σ t)) / P (γ (σ t)), hT, fun t ht ↦ ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, -, -, -⟩ := hγ (σ t) (hσ t ht).1.le
    exact ⟨a1.1, a2, hN t ht, by field_simp; ring, hx t ht⟩
  · -- the start
    have hσ0 : Tendsto σ (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT hT] with t ht using ha.trans (hσ t ht).1
      · have hmono : MonotoneOn (fun s ↦ ∫ y in (0 : ℝ)..s, P (γ y)) (Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun s _ ↦ (hτd s).continuousAt.continuousWithinAt)
            (fun s _ ↦ (hτd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
          rw [(hτd s).deriv]
          exact (hγ s (interior_subset hs)).2.1.le
        have hpos : 0 < ∫ y in (0 : ℝ)..a, P (γ y) :=
          intervalIntegral.intervalIntegral_pos_of_pos_on (hPc.intervalIntegrable _ _)
            (fun s hs ↦ (hγ s hs.1.le).2.1) ha
        filter_upwards [Ioo_mem_nhdsGT hT, Ioo_mem_nhdsGT hpos] with t ht ht'
        by_contra! hle
        have h3 := hmono (mem_Ici.2 ha.le) (mem_Ici.2 (hσ t ht).1.le) hle
        simp only [(hσ t ht).2] at h3
        exact h3.not_gt ht'.2
    have := (hγc.tendsto 0).comp hσ0
    rwa [hγ0] at this
  · -- the end
    obtain ⟨x₂, hx₂⟩ := exists_tendsto_of_deriv hT hx
      (B := fun t ↦ (C + (|N₀| + ε) * C) * t) (B' := fun _ ↦ C + (|N₀| + ε) * C)
      (fun t _ ↦ by simpa using (hasDerivAt_id t).const_mul (C + (|N₀| + ε) * C))
      (fun t ht ↦ by
        obtain ⟨a1, -⟩ := hγ (σ t) (hσ t ht).1.le
        refine (norm_sub_le _ _).trans (add_le_add a1.2.1.le ?_)
        rw [norm_smul, norm_eq_abs]
        have h3 := abs_sub_abs_le_abs_sub (-b (γ (σ t)) / P (γ (σ t))) N₀
        have h4 := hN t ht
        gcongr
        · linarith
        · exact a1.2.2.le)
      (M := (C + (|N₀| + ε) * C) * T) (fun t ht ↦ by
        have : 0 ≤ C := (norm_nonneg _).trans hC.1.le
        gcongr
        exact ht.2.le)
    have hP₂ : P x₂ = 0 :=
      tendsto_nhds_unique ((hP.continuous.tendsto x₂).comp hx₂) (hPlim.comp hσT)
    refine ⟨x₂, hx₂, hP₂, ?_⟩
    refine tendsto_nhds_unique ((hb.continuous.tendsto x₂).comp hx₂) ?_
    have h3 : Tendsto (fun t ↦ (|N₀| + ε) * P (γ (σ t))) (𝓝[<] T) (𝓝 0) := by
      simpa using (hPlim.comp hσT).const_mul (|N₀| + ε)
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    obtain ⟨-, a2, a3, a4, -⟩ := hγ (σ t) (hσ t ht).1.le
    have e2 := mul_le_mul_of_nonneg_right (le_abs_self N₀) a2.le
    have e3 := mul_le_mul_of_nonneg_right (neg_abs_le N₀) a2.le
    simp only [Function.comp_apply]
    rw [norm_eq_abs, abs_le]
    constructor <;> nlinarith

/-- The previous theorem is not empty: such starting points exist in every neighbourhood of `x₀`. -/
theorem exists_finite_start (hP : Differentiable ℝ P) (hb : Differentiable ℝ b)
    (horth : ∀ x, fderiv ℝ P x (W₂ x) = 0) (hP0 : P x₀ = 0) (hb0 : b x₀ = 0)
    (h2 : fderiv ℝ P x₀ (W₁ x₀) < 0) {N₀ : ℝ} (hN₀ : fderiv ℝ b x₀ (W₁ x₀) =
      N₀ * (fderiv ℝ b x₀ (W₂ x₀) - fderiv ℝ P x₀ (W₁ x₀))) {ε : ℝ} (hε : 0 < ε)
    {V : Set F} (hV : V ∈ 𝓝 x₀) : ∃ x₁ ∈ V, 0 < P x₁ ∧ |-b x₁ / P x₁ - N₀| < ε := by
  obtain ⟨u, hu⟩ : ∃ u, u = -(W₁ x₀ - N₀ • W₂ x₀) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = -fderiv ℝ P x₀ (W₁ x₀) := ⟨_, rfl⟩
  have hp0 : 0 < p := by linarith
  have hl : HasDerivAt (fun s : ℝ ↦ x₀ + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀
  have h0 : x₀ + (0 : ℝ) • u = x₀ := by simp
  have dP : HasDerivAt (fun s : ℝ ↦ P (x₀ + s • u)) p 0 := by
    refine ((hP _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).congr_deriv ?_
    rw [h0, hu, map_neg, map_sub, map_smul, horth, hp]; simp
  have db : HasDerivAt (fun s : ℝ ↦ b (x₀ + s • u)) (-N₀ * p) 0 := by
    refine ((hb _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).congr_deriv ?_
    rw [h0, hu, map_neg, map_sub, map_smul, hN₀, hp, smul_eq_mul]; ring
  have d1 : HasDerivAt (fun s : ℝ ↦ b (x₀ + s • u) + (N₀ + ε) * P (x₀ + s • u)) (ε * p) 0 :=
    (db.fun_add (dP.const_mul (N₀ + ε))).congr_deriv (by ring)
  have d2 : HasDerivAt (fun s : ℝ ↦ -b (x₀ + s • u) - (N₀ - ε) * P (x₀ + s • u)) (ε * p) 0 :=
    (db.fun_neg.fun_sub (dP.const_mul (N₀ - ε))).congr_deriv (by ring)
  have key {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c 0) (hc : 0 < c) (hf0 : f 0 = 0) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f s := by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
      (nhdsGT_le_nhdsNE 0)
    filter_upwards [h3.eventually_const_lt hc, self_mem_nhdsWithin] with s hs hs0
    rw [slope_def_field, hf0, sub_zero, sub_zero] at hs
    exact (div_pos_iff_of_pos_right hs0).1 hs
  have hVs : ∀ᶠ s in 𝓝[>] (0 : ℝ), x₀ + s • u ∈ V :=
    (hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (by rwa [h0])
  obtain ⟨s, h3, h4, h5, h6⟩ := (hVs.and ((key dP hp0 (by rw [h0, hP0])).and
    ((key d1 (mul_pos hε hp0) (by rw [h0, hP0, hb0]; simp)).and
      (key d2 (mul_pos hε hp0) (by rw [h0, hP0, hb0]; simp))))).exists
  refine ⟨_, h3, h4, ?_⟩
  rw [abs_lt]
  constructor
  · have : N₀ - ε < -b (x₀ + s • u) / P (x₀ + s • u) := by rw [lt_div_iff₀ h4]; linarith
    linarith
  · have : -b (x₀ + s • u) / P (x₀ + s • u) < N₀ + ε := by rw [div_lt_iff₀ h4]; linarith
    linarith

end Singular

namespace Mechanism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g μ N₀ v₀ ε : ℝ} {φ w : E}

attribute [local irreducible] slipCoeff slipLoad response solve inertial

/-- **Slip motions that reach a singular state with a bounded force.** At the state `(φ, w)` let
`slipCoeff` and `slipLoad` vanish, let `slipLoad` decrease faster than `slipCoeff`, and let `N₀` be
the equilibrium value of the normal force there (`N₀ > 0` means that `slipLoad` decreases without
contact force). Every slip motion that starts close to this state with `slipCoeff > 0` and a normal
force close to `N₀` reaches a state with `slipCoeff = slipLoad = 0` in finite time, and its normal
force stays close to `N₀`. Such starting states exist. -/
theorem exists_finite_slipMotion {M : Mechanism E} (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y)
    (hK : ContDiff ℝ 2 M.K) (hp : M.slipCoeff μ φ = 0) (hb : M.slipLoad g φ w = 0)
    (h1 : fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) < fderiv ℝ (M.slipCoeff μ) φ w)
    (h2 : fderiv ℝ (M.slipCoeff μ) φ w < 0)
    (hN₀ : fderiv ℝ (fun x : (E × E) × ℝ ↦ M.slipLoad g x.1.1 x.1.2) ((φ, w), v₀)
      (M.drift ((φ, w), v₀)) = N₀ * (fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) -
        fderiv ℝ (M.slipCoeff μ) φ w))
    (hv₀ : v₀ < 0) (hε : 0 < ε) (hεN : ε ≤ N₀) {U : Set ((E × E) × ℝ)}
    (hU : U ∈ 𝓝 ((φ, w), v₀)) :
    ∃ V ∈ 𝓝 ((φ, w), v₀), (∃ x ∈ V, 0 < M.slipCoeff μ x.1.1 ∧
        |-M.slipLoad g x.1.1 x.1.2 / M.slipCoeff μ x.1.1 - N₀| < ε) ∧
      ∀ x ∈ V, 0 < M.slipCoeff μ x.1.1 →
        |-M.slipLoad g x.1.1 x.1.2 / M.slipCoeff μ x.1.1 - N₀| < ε →
        ∃ (φ' w' : ℝ → E) (v N : ℝ → ℝ) (T : ℝ), 0 < T ∧ M.SlipMotion g μ φ' w' v N 0 T ∧
          Tendsto (fun t ↦ ((φ' t, w' t), v t)) (𝓝[>] 0) (𝓝 x) ∧
          (∀ t ∈ Ioo 0 T, ((φ' t, w' t), v t) ∈ U ∧ 0 < M.slipCoeff μ (φ' t) ∧ |N t - N₀| < ε) ∧
          ∃ y : (E × E) × ℝ, Tendsto (fun t ↦ ((φ' t, w' t), v t)) (𝓝[<] T) (𝓝 y) ∧
            M.slipCoeff μ y.1.1 = 0 ∧ M.slipLoad g y.1.1 y.1.2 = 0 := by
  have cP : ContDiff ℝ 1 fun x : (E × E) × ℝ ↦ M.slipCoeff μ x.1.1 :=
    (M.contDiff_slipCoeff_vec μ).comp contDiff_fst.fst
  have cb : ContDiff ℝ 1 fun x : (E × E) × ℝ ↦ M.slipLoad g x.1.1 x.1.2 :=
    (M.contDiff_slipLoad g hY hK).comp contDiff_fst
  have horth (x : (E × E) × ℝ) :
      fderiv ℝ (fun x : (E × E) × ℝ ↦ M.slipCoeff μ x.1.1) x (M.kick μ x) = 0 := by
    rw [fderiv_slipCoeff_state]; exact map_zero _
  have e1 : fderiv ℝ (fun x : (E × E) × ℝ ↦ M.slipCoeff μ x.1.1) ((φ, w), v₀)
      (M.drift ((φ, w), v₀)) = fderiv ℝ (M.slipCoeff μ) φ w := fderiv_slipCoeff_state ..
  have e2 : fderiv ℝ (fun x : (E × E) × ℝ ↦ M.slipLoad g x.1.1 x.1.2) ((φ, w), v₀)
      (M.kick μ ((φ, w), v₀)) = fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) :=
    M.fderiv_slipLoad_state hY hK g μ _
  rw [← e1, ← e2] at h1 hN₀
  rw [← e1] at h2
  obtain ⟨V, hV, key⟩ := exists_finite_motion (x₀ := ((φ, w), v₀)) cP cb (M.contDiff_drift hX hK)
    (M.contDiff_kick μ) horth hp h1 h2 hN₀ hε
    (inter_mem hU ((continuous_snd.tendsto ((φ, w), v₀)).eventually_lt_const hv₀))
  refine ⟨V, hV, exists_finite_start (cP.differentiable (by norm_num))
    (cb.differentiable (by norm_num))
    horth hp hb h2 hN₀ hε hV, fun x₁ hx₁ hpos hN₁ ↦ ?_⟩
  obtain ⟨T, x, N, hT, hx, hx0, x₂, hx₂, hP₂, hb₂⟩ := key x₁ hx₁ hpos hN₁
  refine ⟨fun t ↦ (x t).1.1, fun t ↦ (x t).1.2, fun t ↦ (x t).2, N, T, hT,
    ⟨fun t ht ↦ ?_, fun t ht ↦ (hx t ht).1.2, fun t ht ↦ ?_⟩, hx0,
    fun t ht ↦ ⟨(hx t ht).1.1, (hx t ht).2.1, (hx t ht).2.2.1⟩, x₂, hx₂, hP₂, hb₂⟩
  · obtain ⟨-, -, -, -, hd⟩ := hx t ht
    refine (((ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.fst ℝ (E × E) ℝ)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    simp [drift, kick]
  · obtain ⟨-, -, hN, he, hd⟩ := hx t ht
    have hN0 : 0 ≤ N t := by linarith [(abs_lt.1 hN).1]
    have hdyn := dynamics_slip M g μ (x t).1.1 (x t).1.2 (N t)
    rw [he] at hdyn
    refine ⟨_, _, _, ?_, ?_, hdyn, rfl, hN0, le_rfl, mul_zero _⟩
    · refine (((ContinuousLinearMap.snd ℝ E E).comp
        (ContinuousLinearMap.fst ℝ (E × E) ℝ)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
      simp only [drift, kick, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst]
      abel
    · refine ((ContinuousLinearMap.snd ℝ (E × E) ℝ).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
      simp only [drift, kick, ContinuousLinearMap.coe_snd', Prod.snd_sub, Prod.smul_snd, map_neg,
        map_add, map_smul, smul_eq_mul]
      ring

end Mechanism

end LeanPainleve
