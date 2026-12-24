import LeanPainleve.SpatialMotion

/-!
# Energy of a mechanism in space

Friction takes energy out of the mechanism, and a bounded torque puts in only a bounded power per unit
of energy. So the velocities stay bounded in finite time. If moreover `slipCoeff` has a positive lower
bound, the normal force stays bounded: the limits on the torque of real motors exclude a diverging
force in this case.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace SpatialMechanism

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Two times the energy while `P` is on the floor and has the velocity `v`. -/
noncomputable def energy (M : SpatialMechanism E H) (g : ℝ) (φ w : E) (v : H) : ℝ :=
  M.mass * (‖v + fderiv ℝ M.X φ w‖ ^ 2 + (fderiv ℝ M.Y φ w) ^ 2) + M.K φ w w +
    2 * (M.mass * g * M.Y φ)

variable {M : SpatialMechanism E H} {g μ : ℝ} {φ w : ℝ → E} {v : ℝ → H} {N : ℝ → ℝ} {t₀ T t : ℝ}

/-- The energy changes by the power of the friction force and of the motors. -/
theorem SlipMotion.hasDerivAt_energy (h : M.SlipMotion g μ φ w v N t₀ T) (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun t ↦ M.energy g (φ t) (w t) (v t))
      (2 * (M.Q (φ t, w t) (w t) - μ * N t * ‖v t‖)) t := by
  obtain ⟨a, aₜ, F, hw, hv, hc⟩ := h.contact t ht
  have hφ := h.shape t ht
  have hd := h.mem_dom t ht
  have h1 : HasDerivAt (fun t ↦ fderiv ℝ M.Y (φ t)) (fderiv ℝ (fderiv ℝ M.Y) (φ t) (w t)) t :=
    ((contDiffAt_fderiv_Y hd).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hφ
  have h2 : HasDerivAt (fun t ↦ fderiv ℝ M.X (φ t)) (fderiv ℝ (fderiv ℝ M.X) (φ t) (w t)) t :=
    ((contDiffAt_fderiv_X hd).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hφ
  have h3 : HasDerivAt (fun t ↦ M.K (φ t)) (fderiv ℝ M.K (φ t) (w t)) t :=
    ((M.smooth_K _ hd).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hφ
  have h4 : HasDerivAt (fun t ↦ M.Y (φ t)) (fderiv ℝ M.Y (φ t) (w t)) t :=
    ((M.smooth_Y _ hd).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hφ
  refine ((((hv.fun_add (h2.clm_apply hw)).norm_sq.fun_add
    ((h1.clm_apply hw).fun_pow 2)).const_mul M.mass).fun_add
    ((h3.clm_apply hw).clm_apply hw) |>.fun_add
    ((h4.const_mul (M.mass * g)).const_mul 2)).congr_deriv ?_
  have e2 := hc.normal
  have e3 := hc.shape (w t)
  have e4 := M.K_symm (φ t) (w t) a
  have e1 := congrArg (fun y ↦ ⟪v t + fderiv ℝ M.X (φ t) (w t), y⟫) hc.tangential
  have hn : ⟪v t, v t⟫ = ‖v t‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hv0 : ‖v t‖ ≠ 0 := norm_ne_zero_iff.2 (h.sliding t ht)
  simp only [hc.friction, inner_smul_right, inner_neg_right, inner_neg_left, inner_add_left,
    inner_add_right, real_inner_smul_left, hn, real_inner_comm (v t)] at e1 e3 ⊢
  simp only [add_apply]
  rw [e4]
  have e5 : μ * N t / ‖v t‖ * ‖v t‖ ^ 2 = μ * N t * ‖v t‖ := by field_simp
  push_cast
  linear_combination 2 * e1 + 2 * fderiv ℝ M.Y (φ t) (w t) * e2 + 2 * e3 - 2 * e5

/-- **The velocities stay bounded.** The assumption on `Q` holds for motors with bounded torque and
for friction in the joints. -/
theorem SlipMotion.exists_velocity_bound (h : M.SlipMotion g μ φ w v N t₀ T) (hμ : 0 ≤ μ)
    (hg : 0 ≤ g) {c L : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ t ∈ Ioo t₀ T, M.Q (φ t, w t) (w t) ≤ c * (1 + M.K (φ t) (w t) (w t)))
    (hL : ∀ t ∈ Ioo t₀ T, -L ≤ M.Y (φ t)) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo t₀ T) :
    ∃ C, ∀ t ∈ Ioo t₁ T, M.K (φ t) (w t) (w t) ≤ C ∧
      M.mass * ‖v t + fderiv ℝ M.X (φ t) (w t)‖ ^ 2 ≤ C := by
  have hm := M.mass_pos
  have hK (t) (ht : t ∈ Ioo t₀ T) : 0 ≤ M.K (φ t) (w t) (w t) := by
    rcases eq_or_ne (w t) 0 with h0 | h0
    · simp [h0]
    · exact (M.K_pos _ (h.mem_dom t ht) _ h0).le
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ, V = fun t ↦ M.energy g (φ t) (w t) (v t) + (2 * M.mass * g * L + 1) :=
    ⟨_, rfl⟩
  have hge (t) (ht : t ∈ Ioo t₀ T) : 1 + M.K (φ t) (w t) (w t) +
      M.mass * ‖v t + fderiv ℝ M.X (φ t) (w t)‖ ^ 2 ≤ V t := by
    have h1 := mul_le_mul_of_nonneg_left (hL t ht) (mul_nonneg hm.le hg)
    have h2 := mul_nonneg hm.le (sq_nonneg (fderiv ℝ M.Y (φ t) (w t)))
    simp only [hV, energy]
    linarith
  have hd (t) (ht : t ∈ Ioo t₀ T) : HasDerivAt (fun t ↦ V t * exp (-(2 * c * t)))
      (2 * (M.Q (φ t, w t) (w t) - μ * N t * ‖v t‖) * exp (-(2 * c * t)) +
        V t * (exp (-(2 * c * t)) * -(2 * c * 1))) t := by
    refine HasDerivAt.fun_mul ?_ (((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.exp)
    rw [hV]
    exact (h.hasDerivAt_energy ht).add_const _
  have hanti : AntitoneOn (fun t ↦ V t * exp (-(2 * c * t))) (Ioo t₀ T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
      fun t ht ↦ ?_ <;> rw [interior_Ioo] at ht
    · exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [(hd t ht).deriv]
      obtain ⟨a, aₜ, F, -, -, hc'⟩ := h.contact t ht
      have h1 := mul_nonneg (mul_nonneg hμ hc'.normal_nonneg) (norm_nonneg (v t))
      have h2 := hge t ht
      have h3 : 0 ≤ M.mass * ‖v t + fderiv ℝ M.X (φ t) (w t)‖ ^ 2 := by positivity
      have h4 : c * (1 + M.K (φ t) (w t) (w t)) ≤ c * V t := by gcongr; linarith
      have h5 := hQ t ht
      have h6 : 0 ≤ (c * V t - (M.Q (φ t, w t) (w t) - μ * N t * ‖v t‖)) * exp (-(2 * c * t)) :=
        mul_nonneg (by linarith) (exp_pos _).le
      linarith
  refine ⟨V t₁ * exp (-(2 * c * t₁)) * exp (2 * c * T), fun t ht ↦ ?_⟩
  have ht' : t ∈ Ioo t₀ T := ⟨ht₁.1.trans ht.1, ht.2⟩
  have h1 := hanti ht₁ ht' ht.1.le
  simp only at h1
  have h2 := hge t ht'
  have h3 : 0 ≤ M.mass * ‖v t + fderiv ℝ M.X (φ t) (w t)‖ ^ 2 := by positivity
  have h4 := hK t ht'
  have h5 : V t = V t * exp (-(2 * c * t)) * exp (2 * c * t) := by
    rw [mul_assoc, ← exp_add]; simp
  have h6 : exp (2 * c * t) ≤ exp (2 * c * T) := by
    rw [exp_le_exp]; have := ht.2.le; gcongr
  have h7 : V t ≤ V t₁ * exp (-(2 * c * t₁)) * exp (2 * c * T) := by
    rw [h5]
    have h8 : 0 ≤ V t * exp (-(2 * c * t)) := mul_nonneg (by linarith) (exp_pos _).le
    exact mul_le_mul h1 h6 (exp_pos _).le (h8.trans h1)
  exact ⟨by linarith, by linarith⟩

/-- **Bounded normal force.** If `slipCoeff` has a positive lower bound, the normal force of a slip
motion stays bounded in finite time. -/
theorem SlipMotion.exists_force_bound (h : M.SlipMotion g μ φ w v N t₀ T) (hμ : 0 ≤ μ)
    (hg : 0 ≤ g) [FiniteDimensional ℝ E] {c L δ c' : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ t ∈ Ioo t₀ T, M.Q (φ t, w t) (w t) ≤ c * (1 + M.K (φ t) (w t) (w t)))
    (hL : ∀ t ∈ Ioo t₀ T, -L ≤ M.Y (φ t)) (hδ : 0 < δ)
    (hp : ∀ t ∈ Ioo t₀ T, δ ≤ M.slipCoeff μ (φ t) (v t)) (hc' : 0 ≤ c')
    (hb : ∀ t ∈ Ioo t₀ T, -M.slipLoad g (φ t) (w t) ≤ c' * (1 + M.K (φ t) (w t) (w t)))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo t₀ T) : ∃ C, ∀ t ∈ Ioo t₁ T, N t ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_velocity_bound hμ hg hc hQ hL ht₁
  refine ⟨c' * (1 + C) / δ, fun t ht ↦ ?_⟩
  have ht' : t ∈ Ioo t₀ T := ⟨ht₁.1.trans ht.1, ht.2⟩
  obtain ⟨a, aₜ, F, -, -, hcon⟩ := h.contact t ht'
  have h1 := (h.hasDerivAt_state ht').1
  have h2 := mul_le_mul_of_nonneg_right (hp t ht') hcon.normal_nonneg
  have h3 := hb t ht'
  have h4 := mul_le_mul_of_nonneg_left (hC t ht).1 hc'
  rw [le_div_iff₀ hδ]
  linarith

end SpatialMechanism

end LeanPainleve
