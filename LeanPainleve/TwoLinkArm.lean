import LeanPainleve.LimitState

/-!
# Example: an arm of two uniform rods

The lower rod has mass `1` and touches the floor at its lower end; the upper rod has mass `4` and is
hinged to the upper end of the lower one. Both have length `2`. The shape is the pair of the angles
between the rods and the floor.
-/

namespace LeanPainleve

open Real Set Filter Topology ContinuousLinearMap

/-- Kinetic energy of the arm relative to its centre of mass, as a bilinear form. -/
noncomputable def armK (φ : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).smulRight ((17 / 15 : ℝ) • fst ℝ ℝ ℝ + (4 / 5 * cos (φ.1 - φ.2)) • snd ℝ ℝ ℝ) +
    (snd ℝ ℝ ℝ).smulRight ((4 / 5 * cos (φ.1 - φ.2)) • fst ℝ ℝ ℝ + (32 / 15 : ℝ) • snd ℝ ℝ ℝ)

theorem armK_apply (φ w e : ℝ × ℝ) : armK φ w e = 17 / 15 * (w.1 * e.1) + 32 / 15 * (w.2 * e.2) +
    4 / 5 * cos (φ.1 - φ.2) * (w.1 * e.2 + w.2 * e.1) := by
  simp [armK]
  ring

theorem contDiff_armK {n : WithTop ℕ∞} : ContDiff ℝ n armK := by
  have hc : ContDiff ℝ n fun φ : ℝ × ℝ ↦ 4 / 5 * cos (φ.1 - φ.2) := by fun_prop
  refine contDiff_clm_apply_iff.2 fun w ↦ contDiff_clm_apply_iff.2 fun e ↦ ?_
  simp only [armK_apply]
  fun_prop

/-- The arm as a mechanism. -/
noncomputable def arm : Mechanism (ℝ × ℝ) where
  mass := 5
  X φ := 9 / 5 * cos φ.1 + 4 / 5 * cos φ.2
  Y φ := 9 / 5 * sin φ.1 + 4 / 5 * sin φ.2
  K := armK
  mass_pos := by norm_num
  smooth_X := by fun_prop
  smooth_Y := by fun_prop
  smooth_K := contDiff_armK
  K_symm φ w e := by rw [armK_apply, armK_apply]; ring
  K_pos φ w hw := by
    rw [armK_apply]
    have h1 := cos_sq_le_one (φ.1 - φ.2)
    have h2 : 0 < w.1 ^ 2 + w.2 ^ 2 := by
      by_contra! h
      exact hw (Prod.ext (by simpa using (by nlinarith [sq_nonneg w.1, sq_nonneg w.2] : w.1 ^ 2 = 0))
        (by simpa using (by nlinarith [sq_nonneg w.1, sq_nonneg w.2] : w.2 ^ 2 = 0)))
    nlinarith [sq_nonneg (w.1 + cos (φ.1 - φ.2) * w.2), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg w.2),
      sq_nonneg w.1, sq_nonneg w.2]

/-- The data of `arm` describe the two rods. Left: kinetic energy of the rods, whose centres are at
`u₁` and `2 u₁ + u₂` for the unit vectors `u₁`, `u₂` along the rods, with moments of inertia
`1 / 3` and `4 / 3`. Right: energy of the centre of mass plus the energy relative to it. `p` and `q`
are the angular velocities. -/
theorem arm_energy (a b p q : ℝ) :
    1 / 2 * 1 * ((-sin a * p) ^ 2 + (cos a * p) ^ 2) + 1 / 2 * (1 / 3) * p ^ 2 +
      (1 / 2 * 4 * ((-2 * sin a * p - sin b * q) ^ 2 + (2 * cos a * p + cos b * q) ^ 2) +
        1 / 2 * (4 / 3) * q ^ 2) =
      1 / 2 * 5 * ((-(9 / 5 * sin a * p + 4 / 5 * sin b * q)) ^ 2 +
        (9 / 5 * cos a * p + 4 / 5 * cos b * q) ^ 2) + arm.K (a, b) (p, q) (p, q) / 2 := by
  change _ = _ + armK _ _ _ / 2
  rw [armK_apply, cos_sub]
  have h1 := sin_sq_add_cos_sq a
  have h2 := sin_sq_add_cos_sq b
  linear_combination (2 / 5) * p ^ 2 * h1 + (2 / 5) * q ^ 2 * h2

theorem hasFDerivAt_armX (φ : ℝ × ℝ) : HasFDerivAt arm.X
    ((-(9 / 5 * sin φ.1)) • fst ℝ ℝ ℝ + (-(4 / 5 * sin φ.2)) • snd ℝ ℝ ℝ) φ := by
  have h1 := ((hasDerivAt_cos φ.1).const_mul (9 / 5)).comp_hasFDerivAt φ
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h2 := ((hasDerivAt_cos φ.2).const_mul (4 / 5)).comp_hasFDerivAt φ
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  refine (h1.add h2).congr_fderiv ?_
  simp only [mul_neg]

theorem hasFDerivAt_armY (φ : ℝ × ℝ) : HasFDerivAt arm.Y
    ((9 / 5 * cos φ.1) • fst ℝ ℝ ℝ + (4 / 5 * cos φ.2) • snd ℝ ℝ ℝ) φ :=
  (((hasDerivAt_sin φ.1).const_mul (9 / 5)).comp_hasFDerivAt φ
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).add
  (((hasDerivAt_sin φ.2).const_mul (4 / 5)).comp_hasFDerivAt φ
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))

theorem fderiv_armX (φ w : ℝ × ℝ) :
    fderiv ℝ arm.X φ w = -(9 / 5 * sin φ.1 * w.1 + 4 / 5 * sin φ.2 * w.2) := by
  rw [(hasFDerivAt_armX φ).fderiv]
  simp
  ring

theorem fderiv_armY (φ w : ℝ × ℝ) :
    fderiv ℝ arm.Y φ w = 9 / 5 * cos φ.1 * w.1 + 4 / 5 * cos φ.2 * w.2 := by
  rw [(hasFDerivAt_armY φ).fderiv]
  simp

theorem fderiv_fderiv_armY (φ w e : ℝ × ℝ) : fderiv ℝ (fderiv ℝ arm.Y) φ w e =
    -(9 / 5 * sin φ.1 * w.1 * e.1 + 4 / 5 * sin φ.2 * w.2 * e.2) := by
  have h1 := (((hasDerivAt_cos φ.1).const_mul (9 / 5)).comp_hasFDerivAt φ
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).smul_const (fst ℝ ℝ ℝ)
  have h2 := (((hasDerivAt_cos φ.2).const_mul (4 / 5)).comp_hasFDerivAt φ
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).smul_const (snd ℝ ℝ ℝ)
  have h := (h1.add h2).congr_of_eventuallyEq (.of_forall fun x ↦ (hasFDerivAt_armY x).fderiv)
  rw [h.fderiv]
  simp
  ring

/-- Determinant of the inertia, times `225`. -/
noncomputable def armDet (φ : ℝ × ℝ) : ℝ := 544 - 144 * cos (φ.1 - φ.2) ^ 2

theorem armDet_pos (φ : ℝ × ℝ) : 0 < armDet φ := by
  have := cos_sq_le_one (φ.1 - φ.2)
  rw [armDet]
  linarith

theorem arm_solve (φ : ℝ × ℝ) (f : ℝ × ℝ →L[ℝ] ℝ) : arm.solve φ f =
    ((480 * f (1, 0) - 180 * cos (φ.1 - φ.2) * f (0, 1)) / armDet φ,
      (255 * f (0, 1) - 180 * cos (φ.1 - φ.2) * f (1, 0)) / armDet φ) := by
  apply arm.K_injective φ
  rw [arm.K_solve]
  have hd := (armDet_pos φ).ne'
  have hf (e : ℝ × ℝ) : f e = e.1 * f (1, 0) + e.2 * f (0, 1) := by
    have : e = e.1 • ((1, 0) : ℝ × ℝ) + e.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ContinuousLinearMap.ext fun e ↦ ?_
  change _ = armK _ _ _
  rw [armK_apply, hf e]
  field_simp
  rw [armDet]
  ring

/-- The contact coefficient of the arm at the friction coefficient `8 / 15`. -/
theorem arm_slipCoeff (φ : ℝ × ℝ) : arm.slipCoeff (8 / 15) φ =
    8 * (605 - 180 * cos (φ.1 - φ.2) ^ 2 + 405 * cos (2 * φ.1) - 216 * sin (2 * φ.1) -
      30 * cos (2 * φ.2) + 16 * sin (2 * φ.2)) / (5 * armDet φ) := by
  have hd := (armDet_pos φ).ne'
  rw [Mechanism.slipCoeff, Mechanism.response, arm_solve, fderiv_armY]
  simp only [add_apply, smul_apply, fderiv_armX, fderiv_armY, smul_eq_mul]
  change 1 / 5 + _ = _
  field_simp
  rw [armDet, mul_comm φ.1 2, mul_comm φ.2 2, cos_two_mul, sin_two_mul, cos_two_mul, sin_two_mul,
    cos_sub]
  have h1 := sin_sq_add_cos_sq φ.1
  have h2 := sin_sq_add_cos_sq φ.2
  linear_combination (51840 * cos φ.2 * sin φ.2 + 97200 * sin φ.2 ^ 2) * h1 +
    (97200 - 97200 * cos φ.1 ^ 2 + 51840 * cos φ.1 * sin φ.1) * h2

theorem contDiff_arm_slipCoeff : ContDiff ℝ 2 (arm.slipCoeff (8 / 15)) := by
  rw [funext arm_slipCoeff]
  have h : ContDiff ℝ 2 armDet := by unfold armDet; fun_prop
  exact ContDiff.div (by fun_prop) (contDiff_const.mul h)
    fun φ ↦ (mul_pos (by norm_num) (armDet_pos φ)).ne'

/-- The angle between the straight arm and the floor at which the paradox first appears. -/
noncomputable def armAngle : ℝ := arctan 4

theorem cos_armAngle_pos : 0 < cos armAngle := cos_arctan_pos 4

theorem sin_armAngle : sin armAngle = 4 * cos armAngle := by
  have h := tan_arctan 4
  rw [tan_eq_sin_div_cos, div_eq_iff (cos_arctan_pos 4).ne'] at h
  exact h

theorem cos_sq_armAngle : cos armAngle ^ 2 = 1 / 17 := by
  have h := sin_sq_add_cos_sq armAngle
  rw [sin_armAngle] at h
  linarith

/-- The contact coefficient in terms of the deviation `(x, y)` from the straight arm. -/
theorem arm_slipCoeff_add (x y : ℝ) :
    arm.slipCoeff (8 / 15) (armAngle + x, armAngle + y) =
      8 * (90 * (1 - cos (2 * x - 2 * y)) + 459 * (1 - cos (2 * x)) - 34 * (1 - cos (2 * y))) /
        (5 * (544 - 144 * cos (x - y) ^ 2)) := by
  have h1 : cos (2 * armAngle) = -15 / 17 := by rw [cos_two_mul, cos_sq_armAngle]; norm_num
  have h2 : sin (2 * armAngle) = 8 / 17 := by
    rw [sin_two_mul, sin_armAngle]; linear_combination 8 * cos_sq_armAngle
  have h3 : cos (2 * x - 2 * y) = 2 * cos (x - y) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  have h4 : armAngle + x - (armAngle + y) = x - y := by ring
  rw [arm_slipCoeff, armDet]
  dsimp only
  rw [h4, h3, mul_add 2 armAngle x, mul_add 2 armAngle y, cos_add, cos_add, sin_add, sin_add, h1, h2]
  congr 1
  ring

theorem arm_slipCoeff_nonneg (φ : ℝ × ℝ) : 0 ≤ arm.slipCoeff (8 / 15) φ := by
  obtain ⟨x, hx⟩ : ∃ x, φ.1 = armAngle + x := ⟨φ.1 - armAngle, by ring⟩
  obtain ⟨y, hy⟩ : ∃ y, φ.2 = armAngle + y := ⟨φ.2 - armAngle, by ring⟩
  obtain rfl : φ = (armAngle + x, armAngle + y) := Prod.ext hx hy
  rw [arm_slipCoeff_add]
  have h1 := cos_sq_le_one (x - y)
  refine div_nonneg (mul_nonneg (by norm_num) ?_) (by linarith)
  have h2 := sin_sq_add_cos_sq (2 * x)
  have h3 := sin_sq_add_cos_sq (2 * y)
  have h4 := cos_le_one (2 * x)
  have h5 := cos_le_one (2 * x - 2 * y)
  have h6 : 1 - cos (2 * y) ≤ 2 * (1 - cos (2 * x)) + 2 * (1 - cos (2 * x - 2 * y)) := by
    rw [cos_sub]
    nlinarith [sq_nonneg (1 + cos (2 * y) - 2 * cos (2 * x)),
      sq_nonneg (sin (2 * y) - 2 * sin (2 * x))]
  linarith

theorem arm_slipCoeff_pos {μ : ℝ} (h0 : 0 ≤ μ) (h : μ < 8 / 15) (φ : ℝ × ℝ) :
    0 < arm.slipCoeff μ φ := by
  have h1 := arm_slipCoeff_nonneg φ
  have h2 := arm.coeffA_pos φ
  rw [Mechanism.slipCoeff_eq_add] at h1 ⊢
  nlinarith

/-- Below the friction coefficient `8 / 15` the arm has a consistent slip contact in every state. -/
theorem arm_consistent {μ : ℝ} (h0 : 0 ≤ μ) (h : μ < 8 / 15) (g : ℝ) (φ w : ℝ × ℝ) :
    ∃ a aₜ aₙ N F, arm.SlipContact g μ φ w a aₜ aₙ N F :=
  (Mechanism.exists_slipContact_iff arm g μ φ w).2 (.inr (arm_slipCoeff_pos h0 h φ))

/-- Below the friction coefficient `8 / 15` the normal force does not diverge in any slip motion with
bounded angles. -/
theorem arm_not_diverging {g μ : ℝ} (h0 : 0 ≤ μ) (h : μ < 8 / 15) {φ w : ℝ → ℝ × ℝ} {v N : ℝ → ℝ}
    {t₀ T : ℝ} (hT : t₀ < T) (hs : arm.SlipMotion g μ φ w v N t₀ T) {R : ℝ}
    (hR : ∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) : ¬ Tendsto N (𝓝[<] T) atTop := by
  intro hN
  obtain ⟨φ₁, -, -, -, h1, -⟩ := hs.exists_limit (by unfold arm; fun_prop) (by unfold arm; fun_prop)
    contDiff_armK h0 hT hR hN
  exact (arm_slipCoeff_pos h0 h φ₁).ne' h1

theorem hasDerivAt_quotient_deriv {n n₁ Q Q₁ : ℝ → ℝ} {n₂ q₂ : ℝ} (hQ : Q 0 ≠ 0)
    (hn : HasDerivAt n (n₁ 0) 0) (hQ₁ : HasDerivAt Q (Q₁ 0) 0) (hn₁ : HasDerivAt n₁ n₂ 0)
    (hQ₂ : HasDerivAt Q₁ q₂ 0) (h0 : n 0 = 0) (h1 : n₁ 0 = 0) :
    HasDerivAt (fun s ↦ (n₁ s * Q s - n s * Q₁ s) / Q s ^ 2) (n₂ / Q 0) 0 := by
  have h2 : HasDerivAt (fun s ↦ n₁ s * Q s - n s * Q₁ s) (n₂ * Q 0) 0 :=
    ((hn₁.fun_mul hQ₁).fun_sub (hn.fun_mul hQ₂)).congr_deriv (by rw [h0, h1]; ring)
  have h3 : HasDerivAt (fun s ↦ Q s ^ 2) (Q₁ 0 * Q 0 + Q 0 * Q₁ 0) 0 :=
    (hQ₁.fun_mul hQ₁).congr_of_eventuallyEq (.of_forall fun s ↦ pow_two (Q s))
  refine (h2.fun_div h3 (pow_ne_zero 2 hQ)).congr_deriv ?_
  rw [h0, h1]
  field_simp
  ring

/-- Second derivative of a function along a line on which it is a quotient `n / Q` with
`n = n' = 0` at the origin. -/
theorem second_deriv_of_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E → ℝ}
    (hp : Differentiable ℝ p) {H : E →L[ℝ] E →L[ℝ] ℝ} {x w : E} (hH : HasFDerivAt (fderiv ℝ p) H x)
    {n n₁ Q Q₁ : ℝ → ℝ} {n₂ q₂ : ℝ} (heq : ∀ s : ℝ, p (x + s • w) = n s / Q s) (hQ : ∀ s, Q s ≠ 0)
    (hn : ∀ s, HasDerivAt n (n₁ s) s) (hQ₁ : ∀ s, HasDerivAt Q (Q₁ s) s)
    (hn₁ : HasDerivAt n₁ n₂ 0) (hQ₂ : HasDerivAt Q₁ q₂ 0) (h0 : n 0 = 0) (h1 : n₁ 0 = 0) :
    H w w = n₂ / Q 0 := by
  have hl (s : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  have h2 (s : ℝ) : fderiv ℝ p (x + s • w) w = (n₁ s * Q s - n s * Q₁ s) / Q s ^ 2 := by
    have h5 : HasDerivAt (fun s : ℝ ↦ p (x + s • w)) (fderiv ℝ p (x + s • w) w) s :=
      (hp (x + s • w)).hasFDerivAt.comp_hasDerivAt s (hl s)
    rw [funext heq] at h5
    exact h5.unique ((hn s).fun_div (hQ₁ s) (hQ s))
  have h3 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ p (x + s • w) w) (H w w) 0 := by
    have hH' : HasFDerivAt (fderiv ℝ p) H (x + (0 : ℝ) • w) := by rwa [zero_smul, add_zero]
    have h5 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ p (x + s • w)) (H w) 0 :=
      hH'.comp_hasDerivAt (0 : ℝ) (hl 0)
    exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h5)
  have h4 := hasDerivAt_quotient_deriv (hQ 0) (hn 0) (hQ₁ 0) hn₁ hQ₂ h0 h1
  exact h3.unique (h4.congr_of_eventuallyEq (.of_forall h2))

/-- The second derivative of the contact coefficient is positive in the direction `(2, 27)`. -/
theorem arm_second_deriv {H : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ}
    (hH : HasFDerivAt (fderiv ℝ (arm.slipCoeff (8 / 15))) H (armAngle, armAngle)) :
    0 < H (2, 27) (2, 27) := by
  have hc (k s : ℝ) : HasDerivAt (fun s ↦ cos (k * s)) (-(k * sin (k * s))) s :=
    (((hasDerivAt_id s).const_mul k).cos).congr_deriv (by simp; ring)
  have hs (k s : ℝ) : HasDerivAt (fun s ↦ sin (k * s)) (k * cos (k * s)) s :=
    (((hasDerivAt_id s).const_mul k).sin).congr_deriv (by simp; ring)
  have h := second_deriv_of_quotient (contDiff_arm_slipCoeff.differentiable (by norm_num)) hH
    (w := (2, 27))
    (n := fun s ↦ 8 * (90 * (1 - cos (50 * s)) + 459 * (1 - cos (4 * s)) - 34 * (1 - cos (54 * s))))
    (n₁ := fun s ↦ 8 * (4500 * sin (50 * s) + 1836 * sin (4 * s) - 1836 * sin (54 * s)))
    (Q := fun s ↦ 5 * (544 - 72 * (1 + cos (50 * s)))) (Q₁ := fun s ↦ 18000 * sin (50 * s))
    (n₂ := 8 * 133200) (q₂ := 900000) (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) ?_ ?_
    (by simp) (by simp)
  · rw [h]; norm_num
  · have e : ((armAngle, armAngle) : ℝ × ℝ) + s • (2, 27) =
        (armAngle + 2 * s, armAngle + 27 * s) := by ext <;> simp [mul_comm]
    have e1 : cos (50 * s) = 2 * cos (2 * s - 27 * s) ^ 2 - 1 := by
      rw [← cos_two_mul, ← cos_neg]; ring_nf
    have e2 : cos (2 * (2 * s) - 2 * (27 * s)) = cos (50 * s) := by rw [← cos_neg]; ring_nf
    rw [e, arm_slipCoeff_add, e2, e1]
    ring_nf
  · have := cos_le_one (50 * s)
    have h5 : 0 < 5 * (544 - 72 * (1 + cos (50 * s))) := by linarith
    exact h5.ne'
  · refine (((((hc 50 s).const_sub 1).const_mul 90).fun_add
      (((hc 4 s).const_sub 1).const_mul 459)).fun_sub
      (((hc 54 s).const_sub 1).const_mul 34)).const_mul 8 |>.congr_deriv ?_
    ring
  · refine (((((hc 50 s).const_add 1).const_mul 72).const_sub 544).const_mul 5).congr_deriv ?_
    ring
  · refine ((((hs 50 0).const_mul 4500).fun_add ((hs 4 0).const_mul 1836)).fun_sub
      ((hs 54 0).const_mul 1836)).const_mul 8 |>.congr_deriv ?_
    norm_num
  · refine ((hs 50 0).const_mul 18000).congr_deriv ?_
    norm_num

set_option maxSynthPendingDepth 3 in
/-- The inertia is stationary where the arm is straight. -/
theorem fderiv_armK_straight (θ : ℝ) : fderiv ℝ arm.K (θ, θ) = 0 := by
  have h1 : HasFDerivAt (fun φ : ℝ × ℝ ↦ 4 / 5 * cos (φ.1 - φ.2)) (0 : ℝ × ℝ →L[ℝ] ℝ) (θ, θ) := by
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (θ, θ))).fun_sub
      hasFDerivAt_snd).cos.const_mul (4 / 5)).congr_fderiv ?_
    simp
  have h2 := (h1.smul_const ((fst ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ) +
    (snd ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ))).const_add
    ((17 / 15 : ℝ) • (fst ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ) +
      (32 / 15 : ℝ) • (snd ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ))
  have h3 := h2.congr_of_eventuallyEq (f₁ := arm.K) (.of_forall fun φ ↦ by
    refine ContinuousLinearMap.ext fun w ↦ ContinuousLinearMap.ext fun e ↦ ?_
    change armK φ w e = _
    rw [armK_apply]
    simp
    ring)
  rw [h3.fderiv]
  ext <;> simp

theorem arm_loadForm (θ : ℝ) (w e : ℝ × ℝ) : arm.loadForm (θ, θ) w e =
    sin θ * (9 / 5 * w.1 * e.1 + 4 / 5 * w.2 * e.2) := by
  rw [Mechanism.loadForm_apply, fderiv_armK_straight, fderiv_fderiv_armY]
  simp
  ring

theorem arm_response : arm.response (8 / 15) (armAngle, armAngle) =
    (-(51 / 25) * cos armAngle, 17 / 50 * cos armAngle) := by
  rw [Mechanism.response, arm_solve, armDet]
  simp only [add_apply, smul_apply, fderiv_armX, fderiv_armY, smul_eq_mul, sin_armAngle, sub_self,
    cos_zero]
  ext <;> dsimp only <;> ring

/-- **No gap for the arm.** At friction coefficients arbitrarily close to `8 / 15`, below which slip
is always consistent by `arm_consistent`, the normal force of some slip motion of the arm tends to
infinity in finite time, while the arm stays close to the straight configuration at the angle
`arctan 4` to the floor. -/
theorem arm_no_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Ioo (8 / 15 : ℝ) (8 / 15 + ε), ∀ g, 0 < g →
      ∃ (φ w : ℝ → ℝ × ℝ) (v N : ℝ → ℝ) (T : ℝ), 0 < T ∧ arm.SlipMotion g μ φ w v N 0 T ∧
        (∀ t ∈ Ioo 0 T, φ t ∈ Metric.ball (armAngle, armAngle) ε) ∧
        Tendsto N (𝓝[<] T) atTop := by
  have hc := cos_armAngle_pos
  have hH := ((contDiff_arm_slipCoeff.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) (armAngle, armAngle)).hasFDerivAt
  have h₀ : arm.slipCoeff (8 / 15) (armAngle, armAngle) = 0 := by
    simpa using arm_slipCoeff_add 0 0
  refine arm.exists_diverging_slipMotion (w₀ := (2, 27)) (v := (1, 0)) ?_ ?_ contDiff_armK (by norm_num)
    (.of_forall arm_slipCoeff_nonneg) h₀ hH (arm_second_deriv hH) ?_ ?_ ?_ hε
  · unfold arm; fun_prop
  · unfold arm; fun_prop
  · rw [Mechanism.fderiv_slipLoad, Mechanism.loadDeriv, arm_loadForm, arm_loadForm, arm_response]
    ring
  · rw [Mechanism.fderiv_slipLoad, Mechanism.loadDeriv, arm_loadForm, arm_loadForm, arm_response,
      sin_armAngle]
    have : 0 < cos armAngle ^ 2 := by positivity
    nlinarith
  · rw [Mechanism.slipLoad_eq, arm_loadForm, sin_armAngle]
    linarith

end LeanPainleve
