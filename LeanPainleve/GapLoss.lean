import LeanPainleve.OneShape

/-!
# Loss of the gap for several shape variables

For one shape variable, states with a diverging force stay away from the configuration where the
paradox first appears (`Mechanism.eventually_not_jamState`). With two or more shape variables this
can fail: `Mechanism.exists_jamState_of_pos` gives conditions at that configuration under which such
states exist for friction coefficients arbitrarily close to the smallest one.
-/

namespace LeanPainleve

open Real Set Filter Topology

section Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The analytic core of `Mechanism.frequently_jamState`, with `slipCoeff μ φ = A φ + μ * Q φ`, the rate
`L (μ, φ) w` of `slipLoad`, and the quadratic form `B φ w`. -/
theorem frequently_rates {A Q : E → ℝ} {L : ℝ × E → E → ℝ} {B : E → E → ℝ} {μ₀ : ℝ} {φ₀ w₀ v : E}
    (hA : ContDiff ℝ 1 A) (hQ : ContDiff ℝ 1 Q) (hL : ∀ x, Continuous fun q ↦ L q x)
    (hLadd : ∀ q x y (c : ℝ), L q (x + c • y) = L q x + c * L q y)
    (hB : Continuous fun q : E × E ↦ B q.1 q.2) (hQ₀ : Q φ₀ ≠ 0) (h₀ : A φ₀ + μ₀ * Q φ₀ = 0)
    (h₁ : fderiv ℝ A φ₀ + μ₀ • fderiv ℝ Q φ₀ = 0) {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : HasFDerivAt (fun φ ↦ fderiv ℝ A φ + μ₀ • fderiv ℝ Q φ) H φ₀) (hpos : 0 < H w₀ w₀)
    (hw : L (μ₀, φ₀) w₀ = 0) (hv : L (μ₀, φ₀) v ≠ 0) (hB₀ : 0 < B φ₀ w₀) :
    ∃ᶠ q : ℝ × E in 𝓝 (μ₀, φ₀), A q.2 + q.1 * Q q.2 = 0 ∧
      ∃ w, 0 < B q.2 w ∧ fderiv ℝ A q.2 w + q.1 * fderiv ℝ Q q.2 w < L q w ∧ L q w < 0 := by
  -- the shapes `f t` on a line through `φ₀`, and the friction coefficient `n t` with a zero there
  obtain ⟨f, hf⟩ : ∃ f : ℝ → E, ∀ t, f t = φ₀ + t • (-w₀) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ → ℝ, ∀ t, n t = -A (f t) / Q (f t) := ⟨_, fun _ ↦ rfl⟩
  have hf0 : f 0 = φ₀ := by simp [hf]
  have hfd0 : HasDerivAt f (-w₀) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (-w₀)).const_add φ₀
    rw [one_smul] at h
    exact h.congr_of_eventuallyEq (.of_forall hf)
  have hft : Tendsto f (𝓝[>] 0) (𝓝 φ₀) := by
    have := hfd0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [hf0] at this
  have hQt : Tendsto (fun t ↦ Q (f t)) (𝓝[>] 0) (𝓝 (Q φ₀)) := (hQ.continuous.tendsto φ₀).comp hft
  have hn₀ : -A φ₀ / Q φ₀ = μ₀ := by
    field_simp
    linarith
  have hnt : Tendsto n (𝓝[>] 0) (𝓝 μ₀) := by
    have := (((hA.continuous.tendsto φ₀).comp hft).neg).div hQt hQ₀
    rw [hn₀] at this
    exact this.congr fun t ↦ (hn t).symm
  have hqt : Tendsto (fun t ↦ (n t, f t)) (𝓝[>] 0) (𝓝 (μ₀, φ₀)) := hnt.prodMk_nhds hft
  have hLt : ∀ x, Tendsto (fun t ↦ L (n t, f t) x) (𝓝[>] 0) (𝓝 (L (μ₀, φ₀) x)) :=
    fun x ↦ ((hL x).tendsto (μ₀, φ₀)).comp hqt
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  -- correct `w₀` so that the rate becomes `-t ^ 2`
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, ∀ t, σ t = (-t ^ 2 - L (n t, f t) w₀) / L (n t, f t) v :=
    ⟨_, fun _ ↦ rfl⟩
  have hσt : Tendsto σ (𝓝[>] 0) (𝓝 0) := by
    have h1 := hLt w₀
    rw [hw] at h1
    have := (((hid.pow 2).neg).sub h1).div (hLt v) hv
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, sub_zero,
      zero_div] at this
    exact this.congr fun t ↦ (hσ t).symm
  have hWt : Tendsto (fun t ↦ w₀ + σ t • v) (𝓝[>] 0) (𝓝 w₀) := by
    simpa using (hσt.smul_const v).const_add w₀
  have hLW : ∀ᶠ t in 𝓝[>] 0, L (n t, f t) (w₀ + σ t • v) = -t ^ 2 := by
    filter_upwards [(hLt v).eventually_ne hv] with t ht
    rw [hLadd, hσ]
    field_simp
    ring
  -- the rate of `slipCoeff`, divided by `t`
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (fderiv ℝ A (f t) + μ₀ • fderiv ℝ Q (f t))) (𝓝[>] 0)
      (𝓝 (H (-w₀))) := by
    rw [← hf0] at hH
    have := (hH.comp_hasDerivAt (0 : ℝ) hfd0).tendsto_slope_zero_right
    simpa [hf0, h₁] using this
  have h2 : Tendsto (fun t : ℝ ↦ t⁻¹ * (n t - μ₀)) (𝓝[>] 0) (𝓝 0) := by
    have hp : HasFDerivAt (fun φ ↦ A φ + μ₀ * Q φ) (0 : E →L[ℝ] ℝ) (f 0) := by
      rw [hf0, ← h₁]
      exact (hA.differentiable (by norm_num) φ₀).hasFDerivAt.add
        ((hQ.differentiable (by norm_num) φ₀).hasFDerivAt.const_smul μ₀)
    have h3 := (hp.comp_hasDerivAt (0 : ℝ) hfd0).tendsto_slope_zero_right
    have h5 : Tendsto (fun t : ℝ ↦ t⁻¹ * (A (f t) + μ₀ * Q (f t))) (𝓝[>] 0) (𝓝 0) := by
      simpa [hf0, h₀] using h3
    have h4 := h5.neg.div hQt hQ₀
    rw [neg_zero, zero_div] at h4
    refine h4.congr' ?_
    filter_upwards [hQt.eventually_ne hQ₀] with t ht
    change -(t⁻¹ * (A (f t) + μ₀ * Q (f t))) / Q (f t) = _
    rw [hn]
    field_simp
    ring
  have h3 : Tendsto (fun t ↦ fderiv ℝ Q (f t)) (𝓝[>] 0) (𝓝 (fderiv ℝ Q φ₀)) :=
    ((hQ.continuous_fderiv (by norm_num)).tendsto φ₀).comp hft
  have hA' : Tendsto (fun t ↦ t⁻¹ * (fderiv ℝ A (f t) (w₀ + σ t • v) +
      n t * fderiv ℝ Q (f t) (w₀ + σ t • v))) (𝓝[>] 0) (𝓝 (-H w₀ w₀)) := by
    have h4 := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.tendsto _ |>.comp
      ((h1.add (h2.smul h3)).prodMk_nhds hWt)
    rw [zero_smul, add_zero, map_neg, neg_apply] at h4
    refine h4.congr fun t ↦ ?_
    simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hrate : ∀ᶠ t in 𝓝[>] 0, fderiv ℝ A (f t) (w₀ + σ t • v) +
      n t * fderiv ℝ Q (f t) (w₀ + σ t • v) < -t ^ 2 := by
    have h1 := hA'.add hid
    rw [add_zero] at h1
    filter_upwards [h1.eventually_lt_const (neg_neg_of_pos hpos), self_mem_nhdsWithin] with t ht ht0
    have ht0 : 0 < t := ht0
    have h2 := mul_neg_of_pos_of_neg ht0 ht
    rw [mul_add, mul_inv_cancel_left₀ ht0.ne'] at h2
    linarith
  have hBt : ∀ᶠ t in 𝓝[>] 0, 0 < B (f t) (w₀ + σ t • v) :=
    ((hB.tendsto (φ₀, w₀)).comp (hft.prodMk_nhds hWt)).eventually_const_lt hB₀
  refine hqt.frequently (Eventually.frequently ?_)
  filter_upwards [hLW, hrate, hBt, hQt.eventually_ne hQ₀, self_mem_nhdsWithin] with t h1 h2 h3 h4 ht
  have ht : 0 < t := ht
  refine ⟨?_, _, h3, by rw [h1]; exact h2, by rw [h1]; nlinarith [pow_pos ht 2]⟩
  rw [hn]
  field_simp
  ring

end Analysis

namespace Mechanism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (M : Mechanism E) {g μ μ₀ : ℝ} {φ φ₀ w w₀ v : E}

/-- `slipCoeff` at `μ = 0`. -/
noncomputable def coeffA (φ : E) : ℝ := 1 / M.mass + fderiv ℝ M.Y φ (M.solve φ (fderiv ℝ M.Y φ))

/-- Slope of `slipCoeff` as a function of `μ`. -/
noncomputable def coeffQ (φ : E) : ℝ := fderiv ℝ M.Y φ (M.solve φ (fderiv ℝ M.X φ))

/-- `slipLoad` is this bilinear form on the diagonal, up to the constant `-g`. -/
noncomputable def loadForm (φ : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ
      (ContinuousLinearMap.apply ℝ ℝ (M.solve φ (fderiv ℝ M.Y φ)))) ∘L fderiv ℝ M.K φ -
    (1 / 2 : ℝ) • fderiv ℝ M.K φ (M.solve φ (fderiv ℝ M.Y φ)) - fderiv ℝ (fderiv ℝ M.Y) φ

/-- Derivative of `slipLoad` in the shape velocity, at `w` in the direction `v`. -/
noncomputable def loadDeriv (φ w v : E) : ℝ := M.loadForm φ v w + M.loadForm φ w v

omit [FiniteDimensional ℝ E] in
theorem loadForm_apply (φ w v : E) : M.loadForm φ w v =
    fderiv ℝ M.K φ w v (M.solve φ (fderiv ℝ M.Y φ)) -
      fderiv ℝ M.K φ (M.solve φ (fderiv ℝ M.Y φ)) w v / 2 - fderiv ℝ (fderiv ℝ M.Y) φ w v := by
  simp [loadForm]
  ring

omit [FiniteDimensional ℝ E] in
theorem solve_add (φ : E) (f f' : E →L[ℝ] ℝ) : M.solve φ (f + f') = M.solve φ f + M.solve φ f' :=
  map_add _ _ _

omit [FiniteDimensional ℝ E] in
theorem solve_smul (φ : E) (c : ℝ) (f : E →L[ℝ] ℝ) : M.solve φ (c • f) = c • M.solve φ f :=
  map_smul _ _ _

omit [FiniteDimensional ℝ E] in
theorem slipCoeff_eq_add (μ : ℝ) (φ : E) : M.slipCoeff μ φ = M.coeffA φ + μ * M.coeffQ φ := by
  rw [slipCoeff, response, solve_add, solve_smul, map_add, map_smul, coeffA, coeffQ, smul_eq_mul]
  ring

/-- The inverse of the inertia is symmetric. -/
theorem apply_solve (φ : E) (f f' : E →L[ℝ] ℝ) : f (M.solve φ f') = f' (M.solve φ f) := by
  have h1 := DFunLike.congr_fun (M.K_solve φ f) (M.solve φ f')
  have h2 := DFunLike.congr_fun (M.K_solve φ f') (M.solve φ f)
  rw [← h1, ← h2, M.K_symm]

theorem coeffA_pos (φ : E) : 0 < M.coeffA φ := by
  have h := DFunLike.congr_fun (M.K_solve φ (fderiv ℝ M.Y φ)) (M.solve φ (fderiv ℝ M.Y φ))
  have h1 : 0 < 1 / M.mass := one_div_pos.2 M.mass_pos
  rw [coeffA, ← h]
  rcases eq_or_ne (M.solve φ (fderiv ℝ M.Y φ)) 0 with h0 | h0
  · simpa [h0] using M.mass_pos
  · linarith [M.K_pos φ _ h0]

theorem slipLoad_eq (g : ℝ) (φ w : E) : M.slipLoad g φ w = -g + M.loadForm φ w w := by
  rw [slipLoad, apply_solve, inertial_apply, loadForm_apply]
  ring

theorem fderiv_slipLoad (g : ℝ) (φ w v : E) :
    fderiv ℝ (M.slipLoad g φ) w v = M.loadDeriv φ w v := by
  have h : HasFDerivAt (M.slipLoad g φ)
      ((M.loadForm φ w).comp (ContinuousLinearMap.id ℝ E) + (M.loadForm φ).flip w) w := by
    have h1 := ((M.loadForm φ).hasFDerivAt (x := w)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) w)
    have h2 := h1.const_add (-g)
    exact h2.congr_of_eventuallyEq (.of_forall fun x ↦ M.slipLoad_eq g φ x)
  rw [h.fderiv, loadDeriv]
  simp [add_comm]

/-! ### Regularity -/

theorem contDiff_solve {f : E → E →L[ℝ] ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 fun φ ↦ M.solve φ (f φ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine contDiff_iff_contDiffAt.2 fun φ ↦ ?_
  obtain ⟨e, he⟩ := M.K_isInvertible φ
  have h : ContDiffAt ℝ 1 (fun φ ↦ (M.K φ).inverse) φ := by
    have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) e
    rw [he] at h1
    exact h1.comp φ M.smooth_K.contDiffAt
  exact h.clm_apply hf.contDiffAt

omit [FiniteDimensional ℝ E] in
theorem contDiff_fderiv_X : ContDiff ℝ 1 (fderiv ℝ M.X) := M.smooth_X.fderiv_right (by norm_num)

omit [FiniteDimensional ℝ E] in
theorem contDiff_fderiv_Y : ContDiff ℝ 1 (fderiv ℝ M.Y) := M.smooth_Y.fderiv_right (by norm_num)

theorem contDiff_coeffA : ContDiff ℝ 1 M.coeffA :=
  contDiff_const.add (M.contDiff_fderiv_Y.clm_apply (M.contDiff_solve M.contDiff_fderiv_Y))

theorem contDiff_coeffQ : ContDiff ℝ 1 M.coeffQ :=
  M.contDiff_fderiv_Y.clm_apply (M.contDiff_solve M.contDiff_fderiv_X)

theorem continuous_response : Continuous fun q : ℝ × E ↦ M.response q.1 q.2 := by
  simp only [response, solve_add, solve_smul]
  exact ((M.contDiff_solve M.contDiff_fderiv_Y).continuous.comp continuous_snd).add
    (continuous_fst.smul ((M.contDiff_solve M.contDiff_fderiv_X).continuous.comp continuous_snd))

theorem continuous_loadForm : Continuous fun q : E × E × E ↦ M.loadForm q.1 q.2.1 q.2.2 := by
  simp only [loadForm_apply]
  have hK := (M.smooth_K.continuous_fderiv (by norm_num)).comp (continuous_fst (X := E) (Y := E × E))
  have hY := (M.contDiff_fderiv_Y.continuous_fderiv (by norm_num)).comp
    (continuous_fst (X := E) (Y := E × E))
  have he := (M.contDiff_solve M.contDiff_fderiv_Y).continuous.comp
    (continuous_fst (X := E) (Y := E × E))
  have h1 : Continuous fun q : E × E × E ↦ q.2.1 := continuous_snd.fst
  have h2 : Continuous fun q : E × E × E ↦ q.2.2 := continuous_snd.snd
  exact ((((hK.clm_apply h1).clm_apply h2).clm_apply he).sub
    ((((hK.clm_apply he).clm_apply h1).clm_apply h2).div_const 2)).sub
    ((hY.clm_apply h1).clm_apply h2)

theorem fderiv_slipCoeff (μ : ℝ) (φ : E) :
    fderiv ℝ (M.slipCoeff μ) φ = fderiv ℝ M.coeffA φ + μ • fderiv ℝ M.coeffQ φ :=
  (((M.contDiff_coeffA.differentiable (by norm_num) φ).hasFDerivAt.add
    ((M.contDiff_coeffQ.differentiable (by norm_num) φ).hasFDerivAt.const_smul
      μ)).congr_of_eventuallyEq (.of_forall fun x ↦ M.slipCoeff_eq_add μ x)).fderiv

attribute [local irreducible] loadForm response

theorem continuous_loadForm_diag : Continuous fun q : E × E ↦ M.loadForm q.1 q.2 q.2 := by
  have h : Continuous fun q : E × E ↦ (q.1, q.2, q.2) := by fun_prop
  exact M.continuous_loadForm.comp h

theorem continuous_loadDeriv (x : E) :
    Continuous fun q : ℝ × E ↦ M.loadDeriv q.2 x (M.response q.1 q.2) := by
  have hr := M.continuous_response
  have h1 : Continuous fun q : ℝ × E ↦ (q.2, M.response q.1 q.2, x) :=
    continuous_snd.prodMk (hr.prodMk continuous_const)
  have h2 : Continuous fun q : ℝ × E ↦ (q.2, x, M.response q.1 q.2) :=
    continuous_snd.prodMk (continuous_const.prodMk hr)
  have h3 := M.continuous_loadForm.comp h1
  have h4 := M.continuous_loadForm.comp h2
  simp only [Function.comp_def] at h3 h4
  simp only [loadDeriv]
  exact h3.add h4

/-! ### The theorem -/

/-- **Loss of the gap.** Let `slipCoeff μ₀` and its derivative vanish at `φ₀`, as at a configuration
where the paradox first appears. Suppose that for some shape velocity `w₀`

* the second derivative of `slipCoeff μ₀` is positive in the direction `w₀`,
* the contact force does not change `slipLoad` to first order, and this holds for `w₀` but not for
  all shape velocities,
* `slipLoad` without gravity is positive.

Then arbitrarily close to `(μ₀, φ₀)` there are states that satisfy the condition for a diverging
force, for every value of `g`. -/
theorem frequently_jamState (h₀ : M.slipCoeff μ₀ φ₀ = 0) (h₁ : fderiv ℝ (M.slipCoeff μ₀) φ₀ = 0)
    {H : E →L[ℝ] E →L[ℝ] ℝ} (hH : HasFDerivAt (fderiv ℝ (M.slipCoeff μ₀)) H φ₀)
    (hpos : 0 < H w₀ w₀) (hw : fderiv ℝ (M.slipLoad 0 φ₀) w₀ (M.response μ₀ φ₀) = 0)
    (hv : fderiv ℝ (M.slipLoad 0 φ₀) v (M.response μ₀ φ₀) ≠ 0) (hB : 0 < M.slipLoad 0 φ₀ w₀) :
    ∃ᶠ q : ℝ × E in 𝓝 (μ₀, φ₀), ∀ g, 0 < g → ∃ w, M.JamState g q.1 q.2 w := by
  rw [fderiv_slipLoad] at hw hv
  rw [slipLoad_eq, neg_zero, zero_add] at hB
  have hfd := M.fderiv_slipCoeff
  have hQ₀ : M.coeffQ φ₀ ≠ 0 := by
    intro h
    rw [slipCoeff_eq_add, h, mul_zero, add_zero] at h₀
    exact (M.coeffA_pos φ₀).ne' h₀
  rw [hfd] at h₁
  rw [slipCoeff_eq_add] at h₀
  have hH' : HasFDerivAt (fun φ ↦ fderiv ℝ M.coeffA φ + μ₀ • fderiv ℝ M.coeffQ φ) H φ₀ :=
    hH.congr_of_eventuallyEq (.of_forall fun φ ↦ (hfd μ₀ φ).symm)
  refine (frequently_rates (B := fun φ w ↦ M.loadForm φ w w) M.contDiff_coeffA M.contDiff_coeffQ M.continuous_loadDeriv
    (fun q x y c ↦ ?_) M.continuous_loadForm_diag hQ₀ h₀ h₁
    hH' hpos hw hv hB).mono ?_
  · simp only [loadDeriv, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  rintro ⟨μ, φ⟩ ⟨h1, w, h2, h3, h4⟩ g hg
  dsimp only at h1 h2 h3 h4
  have hs : 0 < √(g / M.loadForm φ w w) := sqrt_pos.2 (div_pos hg h2)
  have hs2 : √(g / M.loadForm φ w w) ^ 2 * M.loadForm φ w w = g := by
    rw [sq_sqrt (div_pos hg h2).le, div_mul_cancel₀ _ h2.ne']
  generalize √(g / M.loadForm φ w w) = s at hs hs2
  have hL : fderiv ℝ (M.slipLoad g φ) (s • w) (M.response μ φ) =
      s * M.loadDeriv φ w (M.response μ φ) := by
    rw [fderiv_slipLoad]
    simp only [loadDeriv, map_smul, smul_apply, smul_eq_mul]
    ring
  refine ⟨s • w, ?_, ?_, ?_, ?_⟩
  · rw [slipCoeff_eq_add, h1]
  · rw [slipLoad_eq]
    simp only [map_smul, smul_apply, smul_eq_mul]
    linarith
  · rw [hL, map_smul, smul_eq_mul, hfd]
    exact mul_lt_mul_of_pos_left h3 hs
  · rw [hL]
    exact mul_neg_of_pos_of_neg hs h4

/-- Close to a configuration where the paradox first appears, the condition for a diverging force
needs a friction coefficient above `μ₀`. -/
theorem eventually_lt_of_jamState (hμ₀ : 0 < μ₀)
    (hmin : ∀ᶠ φ in 𝓝 φ₀, 0 ≤ M.slipCoeff μ₀ φ) :
    ∀ᶠ q : ℝ × E in 𝓝 (μ₀, φ₀), ∀ g w, M.JamState g q.1 q.2 w → μ₀ < q.1 := by
  have h1 : ∀ᶠ q : ℝ × E in 𝓝 (μ₀, φ₀), 0 < q.1 :=
    (continuous_fst.tendsto (μ₀, φ₀)).eventually_const_lt hμ₀
  have h2 : ∀ᶠ q : ℝ × E in 𝓝 (μ₀, φ₀), ∀ᶠ φ in 𝓝 q.2, 0 ≤ M.slipCoeff μ₀ φ :=
    (continuous_snd.tendsto (μ₀, φ₀)).eventually hmin.eventually_nhds
  filter_upwards [h1, h2]
  rintro ⟨μ, φ⟩ hμ hφ g w h
  dsimp only at hμ hφ h ⊢
  by_contra! hle
  have hA := M.coeffA_pos φ
  have hp := h.coeff_eq
  have h3 := hφ.self_of_nhds
  rw [slipCoeff_eq_add] at hp h3
  have hQ : M.coeffQ φ < 0 := by
    by_contra! hQ
    linarith [mul_nonneg hμ.le hQ]
  have heq : μ = μ₀ := by
    by_contra hne
    have := mul_neg_of_pos_of_neg (sub_pos.2 (lt_of_le_of_ne hle hne)) hQ
    linarith
  subst heq
  have hloc : IsLocalMin (M.slipCoeff μ) φ := by
    filter_upwards [hφ] with ψ hψ
    rwa [h.coeff_eq]
  have h4 := h.rate_lt
  rw [hloc.fderiv_eq_zero, zero_apply] at h4
  exact h4.not_gt h.rate_neg

/-- **No gap.** Under the assumptions of `frequently_jamState`, at a configuration where the paradox
first appears: for friction coefficients above `μ₀` and arbitrarily close to it, there are states
that satisfy the condition for a diverging force. -/
theorem exists_jamState_of_pos (hμ₀ : 0 < μ₀) (hmin : ∀ᶠ φ in 𝓝 φ₀, 0 ≤ M.slipCoeff μ₀ φ)
    (h₀ : M.slipCoeff μ₀ φ₀ = 0) {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : HasFDerivAt (fderiv ℝ (M.slipCoeff μ₀)) H φ₀) (hpos : 0 < H w₀ w₀)
    (hw : fderiv ℝ (M.slipLoad 0 φ₀) w₀ (M.response μ₀ φ₀) = 0)
    (hv : fderiv ℝ (M.slipLoad 0 φ₀) v (M.response μ₀ φ₀) ≠ 0) (hB : 0 < M.slipLoad 0 φ₀ w₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Ioo μ₀ (μ₀ + ε), ∃ φ ∈ Metric.ball φ₀ ε, ∀ g, 0 < g → ∃ w, M.JamState g μ φ w := by
  have hloc : IsLocalMin (M.slipCoeff μ₀) φ₀ := by
    filter_upwards [hmin] with φ hφ
    rwa [h₀]
  have h1 : ∀ᶠ q : ℝ × E in 𝓝 (μ₀, φ₀), q.1 < μ₀ + ε :=
    (continuous_fst.tendsto (μ₀, φ₀)).eventually_lt_const (by simpa using hε)
  have h2 : ∀ᶠ q : ℝ × E in 𝓝 (μ₀, φ₀), q.2 ∈ Metric.ball φ₀ ε :=
    (continuous_snd.tendsto (μ₀, φ₀)).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨q, hq, h3, h4, h5⟩ := ((M.frequently_jamState h₀ hloc.fderiv_eq_zero hH hpos hw hv
    hB).and_eventually ((M.eventually_lt_of_jamState hμ₀ hmin).and (h1.and h2))).exists
  obtain ⟨w, hw⟩ := hq 1 one_pos
  exact ⟨q.1, ⟨h3 1 w hw, h4⟩, q.2, h5, hq⟩

end Mechanism

end LeanPainleve
