import LeanPainleve.FiniteForce

/-!
# The two-rod arm reaches singular states with a bounded force

For the straight arm at the angle `θ` to the floor, `slipCoeff μ` vanishes if
`μ = (16 + tan² θ) / (15 tan θ)`. For `16 / 3 < tan² θ < 16` the shape velocity `(1, 3)`, scaled so
that `slipLoad` vanishes, satisfies the assumptions of `Mechanism.exists_finite_slipMotion`. These
friction coefficients fill an interval that starts at the critical value `8 / 15`.
-/

namespace LeanPainleve

open Real Set Filter Topology ContinuousLinearMap

/-- Derivative along a line. -/
theorem fderiv_eq_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x u : E}
    {c : ℝ} (hf : DifferentiableAt ℝ f x) (h : HasDerivAt (fun s : ℝ ↦ f (x + s • u)) c 0) :
    fderiv ℝ f x u = c := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h0 : x + (0 : ℝ) • u = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by rw [h0]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) hl).unique h

theorem arm_response_straight (μ θ : ℝ) : arm.response μ (θ, θ) =
    (9 / 5 * (cos θ - μ * sin θ), -(3 / 10) * (cos θ - μ * sin θ)) := by
  rw [Mechanism.response, arm_solve, armDet]
  simp only [add_apply, smul_apply, fderiv_armX, fderiv_armY, smul_eq_mul, sub_self, cos_zero]
  ext <;> dsimp only <;> ring

theorem arm_slipCoeff_straight (μ θ : ℝ) :
    arm.slipCoeff μ (θ, θ) = 1 / 5 + 3 * cos θ * (cos θ - μ * sin θ) := by
  rw [Mechanism.slipCoeff, arm_response_straight, fderiv_armY]
  change 1 / 5 + _ = _
  ring

theorem hasDerivAt_add_mul (θ p : ℝ) : HasDerivAt (fun s : ℝ ↦ θ + s * p) p 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p).const_add θ

theorem arm_fderiv_slipCoeff_straight (μ θ : ℝ) (w : ℝ × ℝ) :
    fderiv ℝ (arm.slipCoeff μ) (θ, θ) w = (81 / 25 * w.1 - 6 / 25 * w.2) *
      (μ * (sin θ ^ 2 - cos θ ^ 2) - 2 * sin θ * cos θ) := by
  refine fderiv_eq_of_line ((arm.contDiff_slipCoeff_vec μ).differentiable (by norm_num) _) ?_
  have hS (p) : HasDerivAt (fun s : ℝ ↦ sin (θ + s * p)) (cos θ * p) 0 := by
    simpa using (hasDerivAt_add_mul θ p).sin
  have hC (p) : HasDerivAt (fun s : ℝ ↦ cos (θ + s * p)) (-(sin θ * p)) 0 := by
    simpa using (hasDerivAt_add_mul θ p).cos
  have hc : HasDerivAt (fun s : ℝ ↦ cos (θ + s * w.1 - (θ + s * w.2))) 0 0 := by
    simpa using ((hasDerivAt_add_mul θ w.1).fun_sub (hasDerivAt_add_mul θ w.2)).cos
  have hD : HasDerivAt (fun s : ℝ ↦ 544 - 144 * cos (θ + s * w.1 - (θ + s * w.2)) ^ 2) 0 0 := by
    simpa using ((hc.fun_pow 2).const_mul 144).const_sub 544
  have hZ (k p : ℝ) : HasDerivAt
      (fun s : ℝ ↦ k * cos (θ + s * p) + μ * -(k * sin (θ + s * p)))
      (k * -(sin θ * p) + μ * -(k * (cos θ * p))) 0 :=
    ((hC p).const_mul k).fun_add (((hS p).const_mul k).fun_neg.const_mul μ)
  have h1 := (((hZ (9 / 5) w.1).const_mul 480).fun_sub
    ((hc.const_mul 180).fun_mul (hZ (4 / 5) w.2))).fun_div hD (by norm_num)
  have h2 := (((hZ (4 / 5) w.2).const_mul 255).fun_sub
    ((hc.const_mul 180).fun_mul (hZ (9 / 5) w.1))).fun_div hD (by norm_num)
  have h3 := ((((hC w.1).const_mul (9 / 5)).fun_mul h1).fun_add
    (((hC w.2).const_mul (4 / 5)).fun_mul h2)).const_add (1 / 5)
  refine (h3.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [Mechanism.slipCoeff, Mechanism.response, arm_solve, fderiv_armY, armDet]
    simp only [add_apply, smul_apply, fderiv_armX, fderiv_armY, smul_eq_mul, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    change 1 / 5 + _ = _
    ring
  · simp only [zero_mul, add_zero, sub_self, cos_zero]
    ring

theorem arm_fderiv_slipLoad_straight (g μ θ : ℝ) (w : ℝ × ℝ) :
    fderiv ℝ (arm.slipLoad g (θ, θ)) w (arm.response μ (θ, θ)) =
      2 * sin θ * (cos θ - μ * sin θ) * (81 / 25 * w.1 - 6 / 25 * w.2) := by
  rw [Mechanism.fderiv_slipLoad, Mechanism.loadDeriv, arm_loadForm, arm_loadForm,
    arm_response_straight]
  ring

theorem arm_fderiv_K (φ u w e : ℝ × ℝ) : fderiv ℝ arm.K φ u w e =
    -(4 / 5 * sin (φ.1 - φ.2) * (u.1 - u.2) * (w.1 * e.2 + w.2 * e.1)) := by
  have hK : HasFDerivAt arm.K (fderiv ℝ arm.K φ) φ :=
    (arm.smooth_K.differentiable (by norm_num) φ).hasFDerivAt
  have hf : DifferentiableAt ℝ (fun φ ↦ arm.K φ w e) φ :=
    (hK.differentiableAt.clm_apply (differentiableAt_const w)).clm_apply (differentiableAt_const e)
  have h1 : fderiv ℝ (fun φ ↦ arm.K φ w e) φ u = fderiv ℝ arm.K φ u w e := by
    have h2 := (hK.clm_apply (hasFDerivAt_const w φ)).clm_apply (hasFDerivAt_const e φ)
    rw [h2.fderiv]
    simp
  rw [← h1]
  refine fderiv_eq_of_line hf ?_
  have h3 := (((((hasDerivAt_add_mul φ.1 u.1).fun_sub (hasDerivAt_add_mul φ.2 u.2)).cos.const_mul
    (4 / 5)).mul_const (w.1 * e.2 + w.2 * e.1)).const_add
      (17 / 15 * (w.1 * e.1) + 32 / 15 * (w.2 * e.2)))
  refine (h3.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · change armK _ _ _ = _
    rw [armK_apply]
    simp
  · simp only [zero_mul, add_zero]
    ring

theorem arm_inertial (φ w e : ℝ × ℝ) : arm.inertial φ w e =
    4 / 5 * sin (φ.1 - φ.2) * (w.2 ^ 2 * e.1 - w.1 ^ 2 * e.2) := by
  rw [Mechanism.inertial_apply, arm_fderiv_K, arm_fderiv_K]
  ring

theorem arm_slipLoad (g : ℝ) (φ w : ℝ × ℝ) : arm.slipLoad g φ w =
    -g + (9 / 5 * cos φ.1 * ((480 * (4 / 5 * sin (φ.1 - φ.2) * w.2 ^ 2) +
        180 * cos (φ.1 - φ.2) * (4 / 5 * sin (φ.1 - φ.2) * w.1 ^ 2)) / armDet φ) -
      4 / 5 * cos φ.2 * ((255 * (4 / 5 * sin (φ.1 - φ.2) * w.1 ^ 2) +
        180 * cos (φ.1 - φ.2) * (4 / 5 * sin (φ.1 - φ.2) * w.2 ^ 2)) / armDet φ)) +
      (9 / 5 * sin φ.1 * w.1 ^ 2 + 4 / 5 * sin φ.2 * w.2 ^ 2) := by
  rw [Mechanism.slipLoad, arm_solve, fderiv_armY, fderiv_fderiv_armY]
  simp only [arm_inertial]
  ring

/-- Rate of `slipLoad` without contact force. -/
theorem arm_fderiv_slipLoad_drift (g θ v : ℝ) (w : ℝ × ℝ) :
    fderiv ℝ (fun x : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ arm.slipLoad g x.1.1 x.1.2) (((θ, θ), w), v)
      (arm.drift (((θ, θ), w), v)) = cos θ * (9 / 5 * w.1 ^ 3 + 4 / 5 * w.2 ^ 3 +
        (w.1 - w.2) * (36 * w.2 ^ 2 + 6 * w.1 ^ 2) / 25) := by
  have h0 : arm.solve (θ, θ) (arm.inertial (θ, θ) w) = 0 := by
    rw [arm_solve, arm_inertial, arm_inertial]
    simp
  have hd := ((arm.contDiff_slipLoad g (by unfold arm; fun_prop) contDiff_armK).comp
    (contDiff_fst (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ))).differentiable (by norm_num)
  refine fderiv_eq_of_line (hd _) ?_
  have hS (p) : HasDerivAt (fun s : ℝ ↦ sin (θ + s * p)) (cos θ * p) 0 := by
    simpa using (hasDerivAt_add_mul θ p).sin
  have hC (p) : HasDerivAt (fun s : ℝ ↦ cos (θ + s * p)) (-(sin θ * p)) 0 := by
    simpa using (hasDerivAt_add_mul θ p).cos
  have hδ := (hasDerivAt_add_mul θ w.1).fun_sub (hasDerivAt_add_mul θ w.2)
  have hc : HasDerivAt (fun s : ℝ ↦ cos (θ + s * w.1 - (θ + s * w.2))) 0 0 := by
    simpa using hδ.cos
  have hs : HasDerivAt (fun s : ℝ ↦ sin (θ + s * w.1 - (θ + s * w.2))) (w.1 - w.2) 0 := by
    simpa using hδ.sin
  have hD : HasDerivAt (fun s : ℝ ↦ 544 - 144 * cos (θ + s * w.1 - (θ + s * w.2)) ^ 2) 0 0 := by
    simpa using ((hc.fun_pow 2).const_mul 144).const_sub 544
  have hq (p : ℝ) := (hs.const_mul (4 / 5)).mul_const (p ^ 2)
  have h1 := (((hq w.2).const_mul 480).fun_add ((hc.const_mul 180).fun_mul (hq w.1))).fun_div hD
    (by norm_num)
  have h2 := (((hq w.1).const_mul 255).fun_add ((hc.const_mul 180).fun_mul (hq w.2))).fun_div hD
    (by norm_num)
  have h3 := (((((hC w.1).const_mul (9 / 5)).fun_mul h1).fun_sub
    (((hC w.2).const_mul (4 / 5)).fun_mul h2)).const_add (-g)).fun_add
      ((((hS w.1).const_mul (9 / 5)).mul_const (w.1 ^ 2)).fun_add
        (((hS w.2).const_mul (4 / 5)).mul_const (w.2 ^ 2)))
  refine (h3.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Mechanism.drift, h0, arm_slipLoad, armDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, neg_zero, smul_zero, add_zero]
  · simp only [zero_mul, add_zero, sub_self, cos_zero, sin_zero]
    ring

/-- **The arm reaches singular states with a bounded force.** Let the straight arm have the angle
`θ` to the floor with `4 / √3 < tan θ < 4`. At the friction coefficient
`μ = (16 + tan² θ) / (15 tan θ)`, which is larger than `8 / 15`, there are a velocity `w` and a
force `N₀ > 0` such that all slip motions which start close to this state with `slipCoeff > 0` and a
normal force close to `N₀` reach a state with `slipCoeff = slipLoad = 0` in finite time, while the
normal force stays close to `N₀`. Such starting states exist. -/
theorem arm_finite_force {g θ μ : ℝ} (hg : 0 < g) (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (h1 : 16 < 3 * tan θ ^ 2) (h2 : tan θ ^ 2 < 16) (hμ : μ = (16 + tan θ ^ 2) / (15 * tan θ)) :
    8 / 15 < μ ∧ ∃ w : ℝ × ℝ, ∃ N₀ > 0, ∀ v₀ < 0, ∀ ε, 0 < ε → ε ≤ N₀ →
      ∀ U ∈ 𝓝 (((θ, θ), w), v₀), ∃ V ∈ 𝓝 (((θ, θ), w), v₀),
        (∃ x ∈ V, 0 < arm.slipCoeff μ x.1.1 ∧
          |-arm.slipLoad g x.1.1 x.1.2 / arm.slipCoeff μ x.1.1 - N₀| < ε) ∧
        ∀ x ∈ V, 0 < arm.slipCoeff μ x.1.1 →
          |-arm.slipLoad g x.1.1 x.1.2 / arm.slipCoeff μ x.1.1 - N₀| < ε →
          ∃ (φ' w' : ℝ → ℝ × ℝ) (v N : ℝ → ℝ) (T : ℝ), 0 < T ∧
            arm.SlipMotion g μ φ' w' v N 0 T ∧
            Tendsto (fun t ↦ ((φ' t, w' t), v t)) (𝓝[>] 0) (𝓝 x) ∧
            (∀ t ∈ Ioo 0 T, ((φ' t, w' t), v t) ∈ U ∧ 0 < arm.slipCoeff μ (φ' t) ∧
              |N t - N₀| < ε) ∧
            ∃ y : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ,
              Tendsto (fun t ↦ ((φ' t, w' t), v t)) (𝓝[<] T) (𝓝 y) ∧
              arm.slipCoeff μ y.1.1 = 0 ∧ arm.slipLoad g y.1.1 y.1.2 = 0 := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tan θ := ⟨_, rfl⟩
  have hst : sin θ = τ * cos θ := by rw [hτ, tan_mul_cos hc.ne']
  have hcc : cos θ ^ 2 * (1 + τ ^ 2) = 1 := by
    have := sin_sq_add_cos_sq θ
    rw [hst] at this
    linarith
  have hτ0 : 0 < τ := by rw [hτ]; exact tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  rw [← hτ] at h1 h2 hμ
  have hμτ : μ * τ = (16 + τ ^ 2) / 15 := by rw [hμ]; field_simp
  -- the velocity `σ (1, 3)`
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ, 0 < σ ∧ 9 * sin θ * σ ^ 2 = g := by
    refine ⟨√(g / (9 * sin θ)), sqrt_pos.2 (by positivity), ?_⟩
    rw [sq_sqrt (by positivity)]
    field_simp
  have r1 : fderiv ℝ (arm.slipCoeff μ) (θ, θ) (σ, 3 * σ) =
      -(63 / 25 * σ * (16 - τ ^ 2) / (15 * τ)) := by
    rw [arm_fderiv_slipCoeff_straight, hst]
    have : (81 / 25 * σ - 6 / 25 * (3 * σ)) * (μ * ((τ * cos θ) ^ 2 - cos θ ^ 2) -
        2 * (τ * cos θ) * cos θ) =
        63 / 25 * σ * (cos θ ^ 2 * (1 + τ ^ 2)) * ((μ * (τ ^ 2 - 1) - 2 * τ) / (1 + τ ^ 2)) := by
      field_simp
      ring
    dsimp only
    rw [this, hcc, hμ]
    field_simp
    ring
  have r3 : fderiv ℝ (arm.slipLoad g (θ, θ)) (σ, 3 * σ) (arm.response μ (θ, θ)) =
      -(2 / 15 * τ * (63 / 25 * σ)) := by
    rw [arm_fderiv_slipLoad_straight, hst]
    have : 2 * (τ * cos θ) * (cos θ - μ * (τ * cos θ)) * (81 / 25 * σ - 6 / 25 * (3 * σ)) =
        2 * τ * cos θ ^ 2 * (1 - μ * τ) * (63 / 25 * σ) := by ring
    dsimp only
    rw [this, hμτ]
    linear_combination (-(2 / 15) * τ * (63 / 25 * σ)) * hcc
  have hlt : -(2 / 15 * τ * (63 / 25 * σ)) < -(63 / 25 * σ * (16 - τ ^ 2) / (15 * τ)) := by
    rw [neg_lt_neg_iff, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ,
      Δ = -(2 / 15 * τ * (63 / 25 * σ)) - -(63 / 25 * σ * (16 - τ ^ 2) / (15 * τ)) :=
    ⟨_, rfl⟩
  have hΔ0 : Δ < 0 := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = cos θ * (9 / 5 * σ ^ 3 + 4 / 5 * (3 * σ) ^ 3 +
        (σ - 3 * σ) * (36 * (3 * σ) ^ 2 + 6 * σ ^ 2) / 25) := ⟨_, rfl⟩
  have hA0 : A < 0 := by
    have : A = -(3 * (cos θ * σ ^ 3)) := by rw [hA]; ring
    rw [this]
    have : 0 < cos θ * σ ^ 3 := by positivity
    linarith
  refine ⟨?_, (σ, 3 * σ), A / Δ, div_pos_of_neg_of_neg hA0 hΔ0, fun v₀ hv₀ ε hε hεN U hU ↦ ?_⟩
  · rw [hμ, lt_div_iff₀ (by positivity)]
    have : τ < 4 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 this) (sub_pos.2 this)]
  · refine Mechanism.exists_finite_slipMotion (by unfold arm; fun_prop) (by unfold arm; fun_prop)
      contDiff_armK ?_ ?_ ?_ ?_ ?_ hv₀ hε hεN hU
    · rw [arm_slipCoeff_straight, hst]
      have : 1 / 5 + 3 * cos θ * (cos θ - μ * (τ * cos θ)) =
        1 / 5 + 3 * cos θ ^ 2 * (1 - μ * τ) := by ring
      rw [this, hμτ]
      linear_combination (-1 / 5) * hcc
    · rw [Mechanism.slipLoad_eq, arm_loadForm]
      dsimp only
      linear_combination hσ2
    · rw [r1, r3]; exact hlt
    · rw [r1, neg_lt_zero]
      have : 0 < 16 - τ ^ 2 := by linarith
      positivity
    · rw [arm_fderiv_slipLoad_drift, r1, r3, ← hΔ, div_mul_cancel₀ _ hΔ0.ne, hA]

end LeanPainleve
