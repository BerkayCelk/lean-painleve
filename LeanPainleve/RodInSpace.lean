import LeanPainleve.SpatialEnergy
import LeanPainleve.Threshold

/-!
# A rod in space

A rod slides on a rough floor on its lower end `P`. The elevation `θ` and the azimuth `ψ` describe its
direction; the floor is the complex plane. For a sliding direction in the vertical plane of the rod the
paradox appears at the friction coefficient `μP θ`, as for a rod in the plane.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

/-- Direction of the azimuth `ψ` in the floor. -/
noncomputable def azimuth (ψ : ℝ) : ℂ := ⟨cos ψ, sin ψ⟩

set_option maxSynthPendingDepth 3 in
/-- Inertia of a rod at elevation `θ`, divided by `m r ^ 2`. -/
noncomputable def rodInertia (θ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    cos θ ^ 2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem rodInertia_apply (θ : ℝ) (a b : ℝ × ℝ) :
    rodInertia θ a b = a.1 * b.1 + cos θ ^ 2 * (a.2 * b.2) := by
  simp [rodInertia]

theorem contDiff_azimuth {n : WithTop ℕ∞} : ContDiff ℝ n azimuth := by
  have h : azimuth = fun ψ ↦ (cos ψ) • (1 : ℂ) + (sin ψ) • Complex.I := by
    funext ψ
    apply Complex.ext <;> simp only [azimuth, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
  rw [h]
  exact (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)

theorem contDiff_cos_sq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞}
    (c : ℝ) (A B : G) : ContDiff ℝ n (fun φ : ℝ × ℝ ↦ c • (A + cos φ.1 ^ 2 • B)) :=
  contDiff_const.smul
    (contDiff_const.add (((contDiff_cos.comp contDiff_fst).pow 2).smul contDiff_const))

/-- A rod of mass `m` with radius of gyration `r`, whose centre of mass has distance `l` from the
contact. The shape is `(θ, ψ)`. -/
noncomputable def rodInSpace (m r l : ℝ) (hm : 0 < m) (hr : 0 < r) :
    SpatialMechanism (ℝ × ℝ) ℂ where
  dom := {φ | φ.1 ∈ Ioo (-(π / 2)) (π / 2)}
  mass := m
  X φ := (l * cos φ.1) • azimuth φ.2
  Y φ := l * sin φ.1
  K φ := (m * r ^ 2) • rodInertia φ.1
  Q _ := 0
  isOpen_dom := isOpen_Ioo.preimage continuous_fst
  mass_pos := hm
  smooth_X φ _ := ((contDiff_const.mul (contDiff_cos.comp contDiff_fst)).smul
    (contDiff_azimuth.comp contDiff_snd)).contDiffAt
  smooth_Y φ _ := (contDiff_const.mul (contDiff_sin.comp contDiff_fst)).contDiffAt
  smooth_K φ _ := (contDiff_cos_sq _ _ _).contDiffAt
  smooth_Q _ _ := contDiffAt_const
  K_symm φ a b := by simp only [smul_apply, rodInertia_apply, smul_eq_mul]; ring
  K_pos φ hφ a ha := by
    have hc : 0 < cos φ.1 := cos_pos_of_mem_Ioo hφ
    simp only [smul_apply, rodInertia_apply, smul_eq_mul]
    have h : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
      by_contra! h
      exact ha (Prod.ext h.1 h.2)
    have h1 : 0 < a.1 * a.1 + cos φ.1 ^ 2 * (a.2 * a.2) := by
      rcases h with h | h
      · have := mul_self_pos.2 h
        have := mul_self_nonneg a.2
        positivity
      · have := mul_self_pos.2 h
        have := mul_self_nonneg a.1
        positivity
    positivity

namespace rodInSpace

variable {m r l g μ : ℝ} {hm : 0 < m} {hr : 0 < r} {θ ψ : ℝ} {v : ℂ}

theorem mem_dom {φ : ℝ × ℝ} (hφ : φ.1 ∈ Ioo (-(π / 2)) (π / 2)) :
    φ ∈ (rodInSpace m r l hm hr).dom := hφ

theorem K_apply (φ a b : ℝ × ℝ) : (rodInSpace m r l hm hr).K φ a b =
    m * r ^ 2 * (a.1 * b.1 + cos φ.1 ^ 2 * (a.2 * b.2)) := by
  rw [← rodInertia_apply]; rfl

theorem hasDerivAt_azimuth (ψ : ℝ) : HasDerivAt azimuth (Complex.I * azimuth ψ) ψ := by
  have h : azimuth = fun ψ ↦ (cos ψ) • (1 : ℂ) + (sin ψ) • Complex.I := by
    funext ψ
    apply Complex.ext <;> simp only [azimuth, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
  rw [h]
  refine (((hasDerivAt_cos ψ).smul_const (1 : ℂ)).add
    ((hasDerivAt_sin ψ).smul_const Complex.I)).congr_deriv ?_
  apply Complex.ext <;> simp

theorem fderiv_X (φ a : ℝ × ℝ) : fderiv ℝ (rodInSpace m r l hm hr).X φ a =
    (-(l * sin φ.1 * a.1)) • azimuth φ.2 +
      (l * cos φ.1 * a.2) • (Complex.I * azimuth φ.2) := by
  have h1 : HasFDerivAt (fun φ : ℝ × ℝ ↦ l * cos φ.1)
      ((l * -sin φ.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) φ :=
    ((hasDerivAt_cos φ.1).const_mul l).comp_hasFDerivAt φ hasFDerivAt_fst
  have h2 : HasFDerivAt (fun φ : ℝ × ℝ ↦ azimuth φ.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (Complex.I * azimuth φ.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) φ :=
    HasFDerivAt.comp (f := Prod.snd) φ (hasDerivAt_azimuth φ.2).hasFDerivAt hasFDerivAt_snd
  have h3 : fderiv ℝ (rodInSpace m r l hm hr).X φ = _ := (h1.smul h2).fderiv
  rw [h3]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_smul, smul_eq_mul]
  rw [add_comm]
  congr 2
  ring

theorem hasFDerivAt_Y (φ : ℝ × ℝ) : HasFDerivAt (rodInSpace m r l hm hr).Y
    ((l * cos φ.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) φ :=
  ((hasDerivAt_sin φ.1).const_mul l).comp_hasFDerivAt (f := Prod.fst) φ hasFDerivAt_fst

theorem fderiv_Y (φ a : ℝ × ℝ) :
    fderiv ℝ (rodInSpace m r l hm hr).Y φ a = l * cos φ.1 * a.1 := by
  rw [(hasFDerivAt_Y φ).fderiv]; simp

theorem second_Y (φ a b : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (rodInSpace m r l hm hr).Y) φ a b = -(l * sin φ.1 * a.1 * b.1) := by
  have h : fderiv ℝ (rodInSpace m r l hm hr).Y =
      fun φ ↦ (l * cos φ.1) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    funext fun φ ↦ (hasFDerivAt_Y φ).fderiv
  have h1 : HasFDerivAt (fun φ : ℝ × ℝ ↦ l * cos φ.1)
      ((l * -sin φ.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) φ :=
    ((hasDerivAt_cos φ.1).const_mul l).comp_hasFDerivAt φ hasFDerivAt_fst
  rw [h, (h1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).fderiv]
  simp

theorem hasFDerivAt_cos_sq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (c : ℝ) (A B : G)
    (φ : ℝ × ℝ) : HasFDerivAt (fun φ : ℝ × ℝ ↦ c • (A + cos φ.1 ^ 2 • B))
      (c • ((2 * cos φ.1 * -sin φ.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight B) φ := by
  have h1 : HasFDerivAt (fun φ : ℝ × ℝ ↦ cos φ.1 ^ 2)
      ((2 * cos φ.1 * -sin φ.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) φ := by
    refine ((hasDerivAt_cos φ.1).fun_pow 2).comp_hasFDerivAt φ hasFDerivAt_fst |>.congr_fderiv ?_
    congr 1
    norm_num
  exact ((h1.smul_const B).const_add A).const_smul c

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fderiv_K (φ a b c : ℝ × ℝ) : fderiv ℝ (rodInSpace m r l hm hr).K φ a b c =
    -(m * r ^ 2 * (2 * cos φ.1 * sin φ.1) * a.1 * b.2 * c.2) := by
  have h3 : fderiv ℝ (rodInSpace m r l hm hr).K φ = _ := (hasFDerivAt_cos_sq _ _ _ φ).fderiv
  rw [h3]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- The shape acceleration caused by a generalised force. -/
theorem solve_eq {φ : ℝ × ℝ} (hφ : φ.1 ∈ Ioo (-(π / 2)) (π / 2)) (f : (ℝ × ℝ) →L[ℝ] ℝ) :
    (rodInSpace m r l hm hr).solve φ f =
      (f (1, 0) / (m * r ^ 2), f (0, 1) / (m * r ^ 2 * cos φ.1 ^ 2)) := by
  have hc : cos φ.1 ≠ 0 := (cos_pos_of_mem_Ioo hφ).ne'
  apply SpatialMechanism.K_injective (M := rodInSpace m r l hm hr) (mem_dom hφ)
  rw [SpatialMechanism.K_solve (mem_dom hφ)]
  refine ContinuousLinearMap.ext fun b ↦ ?_
  have h : f b = b.1 * f (1, 0) + b.2 * f (0, 1) := by
    conv_lhs => rw [show b = b.1 • (1, 0) + b.2 • (0, 1) by ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [K_apply, h]
  field_simp

theorem norm_azimuth (ψ : ℝ) : ‖azimuth ψ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  have := sin_sq_add_cos_sq ψ
  simp only [azimuth]
  linarith

theorem coupling_eq {φ : ℝ × ℝ} (hφ : φ.1 ∈ Ioo (-(π / 2)) (π / 2)) :
    (rodInSpace m r l hm hr).coupling φ =
      (-(l ^ 2 * sin φ.1 * cos φ.1 / (m * r ^ 2))) • azimuth φ.2 := by
  rw [SpatialMechanism.coupling, solve_eq hφ, fderiv_X, fderiv_Y, fderiv_Y]
  simp only [mul_one, mul_zero, zero_div, zero_smul, add_zero]
  congr 1
  ring

/-- The coefficient of the force equation of a rod in space. -/
theorem slipCoeff_eq {φ : ℝ × ℝ} (hφ : φ.1 ∈ Ioo (-(π / 2)) (π / 2)) (μ : ℝ) (v : ℂ) :
    (rodInSpace m r l hm hr).slipCoeff μ φ v =
      (r ^ 2 + l ^ 2 * cos φ.1 ^ 2 +
        μ * l ^ 2 * (sin φ.1 * cos φ.1) * (⟪v, azimuth φ.2⟫ / ‖v‖)) / (m * r ^ 2) := by
  rw [SpatialMechanism.slipCoeff_eq (M := rodInSpace m r l hm hr) (mem_dom hφ), coupling_eq hφ, solve_eq hφ,
    fderiv_Y, fderiv_Y, inner_smul_right]
  have h : (rodInSpace m r l hm hr).mass = m := rfl
  rw [h]
  field_simp
  ring

/-- The load of the force equation of a rod in space. -/
theorem slipLoad_eq {φ : ℝ × ℝ} (hφ : φ.1 ∈ Ioo (-(π / 2)) (π / 2)) (g : ℝ) (w : ℝ × ℝ) :
    (rodInSpace m r l hm hr).slipLoad g φ w =
      -g + l * sin φ.1 * (w.1 ^ 2 + cos φ.1 ^ 2 * w.2 ^ 2) := by
  have hc : cos φ.1 ≠ 0 := (cos_pos_of_mem_Ioo hφ).ne'
  have hQ : (rodInSpace m r l hm hr).Q (φ, w) (1, 0) = 0 := by simp [rodInSpace]
  rw [SpatialMechanism.slipLoad, solve_eq hφ, fderiv_Y, second_Y, SpatialMechanism.free_apply,
    fderiv_K, fderiv_K, hQ]
  field_simp
  ring

/-- The rate at which the contact force turns the sliding direction. -/
theorem turnRate_eq {φ : ℝ × ℝ} (hφ : φ.1 ∈ Ioo (-(π / 2)) (π / 2)) (μ : ℝ) (hv : v ≠ 0) :
    (rodInSpace m r l hm hr).turnRate μ φ v =
      μ / ‖v‖ * (l ^ 2 / (m * r ^ 2)) ^ 2 * (sin φ.1 * cos φ.1 ^ 2) *
        (⟪v, Complex.I * azimuth φ.2⟫ / ‖v‖) ^ 2 *
          (sin φ.1 - μ * cos φ.1 * (⟪v, azimuth φ.2⟫ / ‖v‖)) := by
  have h1 : fderiv ℝ (rodInSpace m r l hm hr).X φ
      ((rodInSpace m r l hm hr).solve φ ((rodInSpace m r l hm hr).pull φ v)) =
      (l ^ 2 * sin φ.1 ^ 2 * ⟪v, azimuth φ.2⟫ / (m * r ^ 2)) • azimuth φ.2 +
        (l ^ 2 * ⟪v, Complex.I * azimuth φ.2⟫ / (m * r ^ 2)) • (Complex.I * azimuth φ.2) := by
    have hc : cos φ.1 ≠ 0 := (cos_pos_of_mem_Ioo hφ).ne'
    rw [fderiv_X, solve_eq hφ, SpatialMechanism.pull_apply, SpatialMechanism.pull_apply, fderiv_X,
      fderiv_X]
    simp only [mul_one, mul_zero, neg_zero, zero_smul, add_zero, zero_add, inner_smul_right]
    congr 2 <;> field_simp
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have he : ⟪azimuth φ.2, azimuth φ.2⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_azimuth, one_pow]
  have hi : ⟪azimuth φ.2, Complex.I * azimuth φ.2⟫ = 0 := by
    simp [Complex.inner]; ring
  have hs : ⟪v, azimuth φ.2⟫ ^ 2 + ⟪v, Complex.I * azimuth φ.2⟫ ^ 2 = ‖v‖ ^ 2 := by
    have := sin_sq_add_cos_sq φ.2
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.inner, azimuth]
    linear_combination (v.re ^ 2 + v.im ^ 2) * this
  rw [SpatialMechanism.turnRate, SpatialMechanism.sideCoupling, SpatialMechanism.response,
    SpatialMechanism.solve_sub, SpatialMechanism.solve_smul, map_sub, map_smul, h1,
    ← SpatialMechanism.coupling, coupling_eq hφ]
  obtain ⟨x, hx⟩ : ∃ x, x = ⟪v, azimuth φ.2⟫ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ⟪v, Complex.I * azimuth φ.2⟫ := ⟨_, rfl⟩
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he, hi, real_inner_comm v, ← hx, ← hy,
    real_inner_comm (azimuth φ.2) (Complex.I * azimuth φ.2)] at hs ⊢
  obtain ⟨α, hα⟩ : ∃ α, α = x / ‖v‖ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = y / ‖v‖ := ⟨_, rfl⟩
  have hx' : x = α * ‖v‖ := by rw [hα]; field_simp
  have hy' : y = β * ‖v‖ := by rw [hβ]; field_simp
  have h2 : α ^ 2 + β ^ 2 = 1 := by
    rw [hα, hβ, div_pow, div_pow, ← add_div, hs, div_self (by positivity)]
  have h3 := sin_sq_add_cos_sq φ.1
  rw [← hα, ← hβ, hx', hy']
  field_simp
  linear_combination (μ * l ^ 4 * sin φ.1 * cos φ.1) * (-(sin φ.1 * cos φ.1 +
    μ * sin φ.1 ^ 2 * α) * h2 + μ * α * β ^ 2 * h3)

theorem turnRate_pos (hl : 0 < l) (hμ : 0 < μ) {φ : ℝ × ℝ} (h₀ : 0 < φ.1) (h₁ : φ.1 < π / 2)
    (hv : v ≠ 0) (hx : ⟪v, azimuth φ.2⟫ ≤ 0) (hy : ⟪v, Complex.I * azimuth φ.2⟫ ≠ 0) :
    0 < (rodInSpace m r l hm hr).turnRate μ φ v := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [turnRate_eq ⟨by linarith, h₁⟩ μ hv]
  have h1 : 0 < (⟪v, Complex.I * azimuth φ.2⟫ / ‖v‖) ^ 2 := by positivity
  have h2 : μ * cos φ.1 * (⟪v, azimuth φ.2⟫ / ‖v‖) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg hx hn.le)
  have h3 : 0 < sin φ.1 - μ * cos φ.1 * (⟪v, azimuth φ.2⟫ / ‖v‖) := by linarith
  positivity

/-- For `μP θ < μ` some sliding directions outside the vertical plane of the rod give
`slipCoeff = 0`, and there `turnRate` is positive. -/
theorem exists_direction (hl : 0 < l) {φ : ℝ × ℝ} (h₀ : 0 < φ.1) (h₁ : φ.1 < π / 2)
    (hμ : μP r l φ.1 < μ) : ∃ v : ℂ, ‖v‖ = 1 ∧ (rodInSpace m r l hm hr).slipCoeff μ φ v = 0 ∧
      0 < (rodInSpace m r l hm hr).turnRate μ φ v := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hP : 0 < μP r l φ.1 := by rw [μP]; positivity
  have hμ0 : 0 < μ := hP.trans hμ
  obtain ⟨q, hq⟩ : ∃ q, q = μP r l φ.1 / μ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rwa [hq, div_lt_one hμ0]
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith
  obtain ⟨v, hv⟩ : ∃ v, v = (-q) • azimuth φ.2 + √(1 - q ^ 2) • (Complex.I * azimuth φ.2) := ⟨_, rfl⟩
  have he : ⟪azimuth φ.2, azimuth φ.2⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_azimuth, one_pow]
  have hi : ⟪azimuth φ.2, Complex.I * azimuth φ.2⟫ = 0 := by
    simp [Complex.inner]; ring
  have hi' : ⟪Complex.I * azimuth φ.2, azimuth φ.2⟫ = 0 := by rw [real_inner_comm, hi]
  have hj : ⟪Complex.I * azimuth φ.2, Complex.I * azimuth φ.2⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_mul, norm_azimuth, Complex.norm_I]; norm_num
  have hx : ⟪v, azimuth φ.2⟫ = -q := by
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left, he, hi']; ring
  have hy : ⟪v, Complex.I * azimuth φ.2⟫ = √(1 - q ^ 2) := by
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left, hi, hj]; ring
  have hn : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    nth_rw 2 [hv]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
    nlinarith [sq_sqrt hq2.le]
  refine ⟨v, hn, ?_, turnRate_pos hl hμ0 h₀ h₁ (norm_ne_zero_iff.1 (by rw [hn]; norm_num))
    (by rw [hx]; linarith) (by rw [hy]; exact (sqrt_pos.2 hq2).ne')⟩
  rw [slipCoeff_eq ⟨by linarith, h₁⟩, hx, hn, hq, μP]
  field_simp
  ring

/-- **In space the critical friction coefficient for a diverging force is `μMin`.** For `μMin r l < μ`
there are a shape `φ` and a sliding velocity `v` with the following property. From every state in a
neighbourhood of the state `(φ, 0, v)` with `slipCoeff > 0` a slip motion starts whose normal force
tends to infinity in finite time. Such starting states exist in every neighbourhood of `(φ, 0, v)`. -/
theorem exists_diverging (hl : 0 < l) (hg : 0 < g) (hμ : μMin r l < μ) :
    ∃ (φ : ℝ × ℝ) (v : ℂ), 0 < φ.1 ∧ φ.1 < π / 2 ∧ ∃ V ∈ 𝓝 ((φ, (0 : ℝ × ℝ)), v),
      (∀ x ∈ V, 0 < (rodInSpace m r l hm hr).slipCoeff μ x.1.1 x.2 →
        ∃ (φ' w' : ℝ → ℝ × ℝ) (v' : ℝ → ℂ) (N : ℝ → ℝ) (T : ℝ), 0 < T ∧
          (rodInSpace m r l hm hr).SlipMotion g μ φ' w' v' N 0 T ∧
          Tendsto (fun t ↦ ((φ' t, w' t), v' t)) (𝓝[>] 0) (𝓝 x) ∧ Tendsto N (𝓝[<] T) atTop) ∧
      ∃ᶠ x in 𝓝 ((φ, (0 : ℝ × ℝ)), v), 0 < (rodInSpace m r l hm hr).slipCoeff μ x.1.1 x.2 := by
  have h₀ := θMin_pos (l := l) hr
  have h₁ := θMin_lt_pi_div_two (r := r) (l := l)
  obtain ⟨v, hn, hp, ht⟩ := exists_direction (m := m) (hm := hm) (hr := hr) (φ := (θMin r l, 0)) hl
    h₀ h₁ (by simpa [μP_θMin hr hl] using hμ)
  have hv : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; norm_num)
  have hφ : (θMin r l, (0 : ℝ)).1 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by dsimp only; linarith, h₁⟩
  have hb : (rodInSpace m r l hm hr).slipLoad g (θMin r l, 0) 0 < 0 := by
    rw [slipLoad_eq hφ]; simpa using hg
  obtain ⟨V, hV, key⟩ := SpatialMechanism.exists_diverging_slipMotion (mem_dom hφ) hv hp hb ht
    univ_mem one_pos
  refine ⟨(θMin r l, 0), v, h₀, h₁, V, hV, fun x hx hpx ↦ ?_, ?_⟩
  · obtain ⟨φ', w', v', N, T, y, hT, -, h1, -, h2, -, -, -, h3, -⟩ := key x hx hpx
    exact ⟨φ', w', v', N, T, hT, h1, h2, h3⟩
  · exact SpatialMechanism.frequently_slipCoeff_pos (mem_dom hφ) hv hp ht

/-- Below `μMin` the coefficient `slipCoeff` has a positive lower bound. -/
theorem slipCoeff_lower_bound (hl : 0 < l) (hμ : 0 ≤ μ) (hμ' : μ < μMin r l) {φ : ℝ × ℝ}
    (hφ : φ.1 ∈ Ioo (-(π / 2)) (π / 2)) (v : ℂ) :
    (1 - μ / μMin r l) / m ≤ (rodInSpace m r l hm hr).slipCoeff μ φ v := by
  have hc := cos_pos_of_mem_Ioo hφ
  obtain ⟨q, hq⟩ : ∃ q, q = √(r ^ 2 + l ^ 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq2 : q ^ 2 = r ^ 2 + l ^ 2 := by rw [hq, sq_sqrt (by positivity)]
  have hM : μMin r l = 2 * r * q / l ^ 2 := by rw [μMin, hq]
  have hM0 : 0 < μMin r l := by rw [hM]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = μ / μMin r l := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rwa [hρ, div_lt_one hM0]
  have hμρ : μ * l ^ 2 = ρ * (2 * r * q) := by
    rw [hρ, hM]; field_simp
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪v, azimuth φ.2⟫ / ‖v‖ := ⟨_, rfl⟩
  have hα1 : |α| ≤ 1 := by
    rw [hα, abs_div, abs_norm]
    refine div_le_one_of_le₀ ?_ (norm_nonneg v)
    simpa [norm_azimuth] using abs_real_inner_le_norm v (azimuth φ.2)
  rw [slipCoeff_eq hφ, ← hα, ← hρ, div_le_div_iff₀ hm (by positivity)]
  have h1 : 2 * r * q * (|sin φ.1| * cos φ.1) ≤ r ^ 2 * sin φ.1 ^ 2 + q ^ 2 * cos φ.1 ^ 2 := by
    have := sq_nonneg (r * |sin φ.1| - q * cos φ.1)
    have h2 := sq_abs (sin φ.1)
    nlinarith
  have h3 : -(|sin φ.1| * cos φ.1) ≤ sin φ.1 * cos φ.1 * α := by
    have h4 : |sin φ.1 * cos φ.1 * α| ≤ |sin φ.1| * cos φ.1 * 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hc]; gcongr
    linarith [neg_abs_le (sin φ.1 * cos φ.1 * α)]
  have h5 : r ^ 2 + l ^ 2 * cos φ.1 ^ 2 = r ^ 2 * sin φ.1 ^ 2 + q ^ 2 * cos φ.1 ^ 2 := by
    rw [hq2]; linear_combination -r ^ 2 * sin_sq_add_cos_sq φ.1
  have h6 : 0 ≤ l ^ 2 * cos φ.1 ^ 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ρ * (2 * r * q) by positivity)
  have h8 := mul_le_mul_of_nonneg_left h1 hρ0
  rw [← h5] at h8
  have h9 := mul_nonneg (sub_nonneg.2 hρ1.le) h6
  have h10 : (1 - ρ) * r ^ 2 ≤ r ^ 2 + l ^ 2 * cos φ.1 ^ 2 +
      μ * l ^ 2 * (sin φ.1 * cos φ.1) * α := by
    rw [hμρ]
    linarith
  linarith [mul_le_mul_of_nonneg_right h10 hm.le]

/-- **Below `μMin` the normal force stays bounded.** Together with `exists_diverging` this shows that
`μMin` is the critical friction coefficient for a rod in space. In the plane it is
`2 / √3 * μMin`. -/
theorem force_bounded (hl : 0 < l) (hg : 0 < g) (hμ : 0 ≤ μ) (hμ' : μ < μMin r l)
    {φ w : ℝ → ℝ × ℝ} {v : ℝ → ℂ} {N : ℝ → ℝ} {t₀ T t₁ : ℝ}
    (h : (rodInSpace m r l hm hr).SlipMotion g μ φ w v N t₀ T) (ht₁ : t₁ ∈ Ioo t₀ T) :
    ∃ C, ∀ t ∈ Ioo t₁ T, N t ≤ C := by
  have hdom (t) (ht : t ∈ Ioo t₀ T) : (φ t).1 ∈ Ioo (-(π / 2)) (π / 2) := h.mem_dom t ht
  have hρ : 0 < 1 - μ / μMin r l := sub_pos.2 ((div_lt_one (hμ.trans_lt hμ')).2 hμ')
  refine h.exists_force_bound hμ hg.le (c := 0) (L := l) (c' := g + l / (m * r ^ 2)) le_rfl
    (fun t _ ↦ ?_) (fun t _ ↦ ?_) (div_pos hρ hm)
    (fun t ht ↦ slipCoeff_lower_bound hl hμ hμ' (hdom t ht) (v t)) (by positivity) (fun t ht ↦ ?_) ht₁
  · simp [rodInSpace]
  · change -l ≤ l * sin (φ t).1
    nlinarith [neg_one_le_sin (φ t).1]
  · rw [slipLoad_eq (hdom t ht), K_apply]
    have hs := neg_one_le_sin (φ t).1
    obtain ⟨S, hS⟩ : ∃ S, S = (w t).1 ^ 2 + cos (φ t).1 ^ 2 * (w t).2 ^ 2 := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by rw [hS]; positivity
    have h1 : m * r ^ 2 * ((w t).1 * (w t).1 + cos (φ t).1 ^ 2 * ((w t).2 * (w t).2)) =
        m * r ^ 2 * S := by rw [hS]; ring
    rw [h1, ← hS]
    have h2 : (g + l / (m * r ^ 2)) * (1 + m * r ^ 2 * S) =
        g + l / (m * r ^ 2) + g * (m * r ^ 2 * S) + l * S := by field_simp; ring
    have h3 : 0 ≤ l / (m * r ^ 2) := by positivity
    have h4 : 0 ≤ g * (m * r ^ 2 * S) := by positivity
    have h5 : 0 ≤ l * S * (sin (φ t).1 + 1) := mul_nonneg (by positivity) (by linarith)
    rw [h2]
    linarith

end rodInSpace

end LeanPainleve
