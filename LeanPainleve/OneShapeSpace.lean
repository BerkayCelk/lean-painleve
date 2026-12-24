import LeanPainleve.SpatialMotion

/-!
# One shape variable in space

For a mechanism with one shape variable in space `turnRate` is never positive at a state with
`slipCoeff = 0`, and it is negative if the centre of mass can move perpendicular to the sliding
direction. So the contact force turns the sliding direction away from such a state. For a rod, which
has two shape variables, it is the other way round. A mass on an oblique rail is an example.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace SpatialMechanism

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : SpatialMechanism ℝ H}
  {μ φ : ℝ} {v : H}

theorem apply_eq_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ℝ →L[ℝ] G)
    (s : ℝ) : f s = s • f 1 := by
  conv_lhs => rw [show s = s • (1 : ℝ) by simp]
  rw [map_smul]

/-- **With one shape variable the contact force turns the sliding direction away.** -/
theorem turnRate_one_shape (hφ : φ ∈ M.dom) (hv : v ≠ 0) (hp : M.slipCoeff μ φ v = 0) :
    M.turnRate μ φ v = -(μ / (M.mass * M.K φ 1 1 * ‖v‖)) *
      ‖fderiv ℝ M.X φ 1 - (⟪v, fderiv ℝ M.X φ 1⟫ / ‖v‖ ^ 2) • v‖ ^ 2 := by
  have hm := M.mass_pos.ne'
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hk : M.K φ 1 1 ≠ 0 := (M.K_pos φ hφ 1 one_ne_zero).ne'
  obtain ⟨x, hx⟩ : ∃ x, x = fderiv ℝ M.X φ 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = fderiv ℝ M.Y φ 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = M.response μ φ v := ⟨_, rfl⟩
  have h1 : M.solve φ (fderiv ℝ M.Y φ) = y / M.K φ 1 1 := by
    have h2 := DFunLike.congr_fun (K_solve hφ (fderiv ℝ M.Y φ)) 1
    rw [apply_eq_smul (M.K φ), smul_apply, smul_eq_mul, ← hy] at h2
    rw [← h2]; field_simp
  have h3 : s * y = -(1 / M.mass) := by
    rw [slipCoeff, ← hs, apply_eq_smul (fderiv ℝ M.Y φ), ← hy, smul_eq_mul] at hp
    linarith
  have h4 : M.sideCoupling φ v = (y / M.K φ 1 1) • (x - (⟪v, x⟫ / ‖v‖ ^ 2) • v) := by
    rw [sideCoupling, coupling, h1, apply_eq_smul (fderiv ℝ M.X φ), ← hx, real_inner_smul_right, smul_sub,
      smul_smul]
    congr 2
    ring
  have h5 : ⟪v, x - (⟪v, x⟫ / ‖v‖ ^ 2) • v⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have h6 : ⟪x, x - (⟪v, x⟫ / ‖v‖ ^ 2) • v⟫ = ‖x - (⟪v, x⟫ / ‖v‖ ^ 2) • v‖ ^ 2 := by
    obtain ⟨u, hu⟩ : ∃ u, u = x - (⟪v, x⟫ / ‖v‖ ^ 2) • v := ⟨_, rfl⟩
    have h7 : x = u + (⟪v, x⟫ / ‖v‖ ^ 2) • v := by rw [hu]; abel
    rw [← hu] at h5 ⊢
    conv_lhs => rw [h7]
    rw [inner_add_left, real_inner_smul_left, h5, real_inner_self_eq_norm_sq]
    ring
  rw [turnRate, ← hs, apply_eq_smul (fderiv ℝ M.X φ) s, ← hx, h4, real_inner_smul_left, real_inner_smul_right,
    h6]
  have h7 : s = -(1 / M.mass) / y := by
    have hy0 : y ≠ 0 := by
      rintro h
      rw [h, mul_zero] at h3
      have := one_div_pos.2 M.mass_pos
      linarith
    rw [← h3]; field_simp
  have hy0 : y ≠ 0 := by
    rintro h
    rw [h, mul_zero] at h3
    have := one_div_pos.2 M.mass_pos
    linarith
  rw [h7]
  field_simp

theorem turnRate_one_shape_nonpos (hφ : φ ∈ M.dom) (hμ : 0 ≤ μ) (hv : v ≠ 0)
    (hp : M.slipCoeff μ φ v = 0) : M.turnRate μ φ v ≤ 0 := by
  have h1 := M.K_pos φ hφ 1 one_ne_zero
  have h2 := M.mass_pos
  rw [turnRate_one_shape hφ hv hp, neg_mul]
  exact neg_nonpos.2 (by positivity)

end SpatialMechanism

/-- A massless block slides on the floor and carries a mass on a straight rail. The rail has the slope
`45°` and the horizontal direction `1 + i`. -/
noncomputable def railMechanism : SpatialMechanism ℝ ℂ where
  dom := univ
  mass := 1
  X φ := φ • (1 + Complex.I)
  Y φ := φ
  K _ := ContinuousLinearMap.mul ℝ ℝ
  Q _ := 0
  isOpen_dom := isOpen_univ
  mass_pos := one_pos
  smooth_X _ _ := contDiffAt_id.smul contDiffAt_const
  smooth_Y _ _ := contDiffAt_id
  smooth_K _ _ := contDiffAt_const
  smooth_Q _ _ := contDiffAt_const
  K_symm _ a b := by simp [mul_comm]
  K_pos _ _ a ha := by simpa using mul_self_pos.2 ha

namespace railMechanism

theorem fderiv_X (φ : ℝ) : fderiv ℝ railMechanism.X φ 1 = 1 + Complex.I := by
  have h : HasDerivAt railMechanism.X ((1 : ℝ) • (1 + Complex.I)) φ :=
    (hasDerivAt_id' φ).smul_const (1 + Complex.I)
  rw [h.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_smul]

theorem fderiv_Y (φ : ℝ) : fderiv ℝ railMechanism.Y φ = ContinuousLinearMap.id ℝ ℝ :=
  fderiv_id

theorem K_eq (φ : ℝ) : railMechanism.K φ 1 1 = 1 := by simp [railMechanism]

theorem solve_eq (φ : ℝ) (f : ℝ →L[ℝ] ℝ) : railMechanism.solve φ f = f 1 := by
  have h := DFunLike.congr_fun (SpatialMechanism.K_solve (M := railMechanism) (mem_univ φ) f) 1
  rw [SpatialMechanism.apply_eq_smul (railMechanism.K φ), smul_apply, K_eq] at h
  simpa using h

theorem slipCoeff_eq (φ : ℝ) : railMechanism.slipCoeff 2 φ 1 = 0 := by
  have h : railMechanism.mass = 1 := rfl
  rw [SpatialMechanism.slipCoeff_eq (M := railMechanism) (mem_univ φ), SpatialMechanism.coupling,
    solve_eq, fderiv_Y, h]
  simp only [ContinuousLinearMap.id_apply]
  rw [fderiv_X]
  simp [Complex.inner]
  norm_num

theorem slipLoad_eq (g φ w : ℝ) : railMechanism.slipLoad g φ w = -g := by
  have hQ : railMechanism.Q (φ, w) = 0 := rfl
  have hK : fderiv ℝ railMechanism.K φ = 0 := fderiv_const_apply _
  have hY : fderiv ℝ railMechanism.Y = fun _ ↦ ContinuousLinearMap.id ℝ ℝ := funext fderiv_Y
  have h1 : railMechanism.free φ w = 0 := by
    ext
    rw [SpatialMechanism.free_apply, hQ, hK]
    simp
  rw [SpatialMechanism.slipLoad, h1, hY, solve_eq]
  simp

theorem turnRate_neg (φ : ℝ) : railMechanism.turnRate 2 φ 1 < 0 := by
  have h : railMechanism.mass = 1 := rfl
  rw [SpatialMechanism.turnRate_one_shape (mem_univ φ) one_ne_zero (slipCoeff_eq φ), fderiv_X, K_eq, h]
  have h1 : (1 + Complex.I - (⟪(1 : ℂ), 1 + Complex.I⟫ / ‖(1 : ℂ)‖ ^ 2) • (1 : ℂ)) = Complex.I := by
    simp [Complex.inner]
  rw [h1]
  simp

/-- **The sliding block with a rail.** For `μ = 2` and sliding velocity `1` the state is singular, and
no slip motion with `slipCoeff > 0` tends to it in finite time. -/
theorem not_tendsto {g : ℝ} (hg : 0 < g) (φ w : ℝ) {φ' w' : ℝ → ℝ} {v' : ℝ → ℂ} {N : ℝ → ℝ}
    {t₀ T : ℝ} (hT : t₀ < T) (h : railMechanism.SlipMotion g 2 φ' w' v' N t₀ T)
    (hpos : ∀ t ∈ Ioo t₀ T, 0 < railMechanism.slipCoeff 2 (φ' t) (v' t)) :
    ¬ Tendsto (fun t ↦ ((φ' t, w' t), v' t)) (𝓝[<] T) (𝓝 ((φ, w), 1)) :=
  SpatialMechanism.SlipMotion.not_tendsto (mem_univ φ) one_ne_zero (slipCoeff_eq φ)
    (by rw [slipLoad_eq]; linarith) (turnRate_neg φ) hT h hpos

end railMechanism

end LeanPainleve
