import LeanPainleve.SpatialMotion
import LeanPainleve.SlipDirections

/-!
# The critical friction coefficient of a mechanism in space

At a shape `φ` the paradox starts at the friction coefficient `onset φ`. If a tangential impulse in the
direction of `coupling φ` moves `P` in another direction too, then for friction coefficients slightly
above `onset φ` the contact force turns some sliding directions towards the paradox and others away
from it. If these shapes are dense, a diverging force exists for friction coefficients arbitrarily close
to the smallest one with the paradox (`sInf_attracting_eq`). In the plane this is false.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace SpatialMechanism

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [FiniteDimensional ℝ E]

/-- Normal acceleration of `P` caused by a unit normal force. -/
noncomputable def normalResp (M : SpatialMechanism E H) (φ : E) : ℝ :=
  1 / M.mass + fderiv ℝ M.Y φ (M.solve φ (fderiv ℝ M.Y φ))

/-- Smallest friction coefficient with the paradox at the shape `φ`. -/
noncomputable def onset (M : SpatialMechanism E H) (φ : E) : ℝ := M.normalResp φ / ‖M.coupling φ‖

/-- Horizontal velocity of `P` relative to the centre of mass caused by a horizontal impulse at `P`. -/
noncomputable def sideResp (M : SpatialMechanism E H) (φ : E) : H →L[ℝ] H :=
  (fderiv ℝ M.X φ).comp ((M.K φ).inverse.comp
    ((ContinuousLinearMap.compL ℝ E H ℝ).flip (fderiv ℝ M.X φ) |>.comp (innerSL ℝ)))

/-- A horizontal impulse in the direction of `coupling φ` moves `P` in another direction too. -/
def Skew (M : SpatialMechanism E H) (φ : E) : Prop :=
  ∀ s : ℝ, M.sideResp φ (M.coupling φ) ≠ s • M.coupling φ

variable {M : SpatialMechanism E H} {g μ : ℝ} {φ : E} {v : H}

omit [FiniteDimensional ℝ E] in
theorem sideResp_apply (f : H) :
    M.sideResp φ f = fderiv ℝ M.X φ (M.solve φ (M.pull φ f)) := rfl

theorem sideResp_symm (hφ : φ ∈ M.dom) (f f' : H) : ⟪M.sideResp φ f, f'⟫ = ⟪M.sideResp φ f', f⟫ := by
  rw [sideResp_apply, sideResp_apply, real_inner_comm, ← pull_apply, apply_solve hφ, pull_apply,
    real_inner_comm]

theorem normalResp_pos (hφ : φ ∈ M.dom) : 0 < M.normalResp φ := by
  have h1 := one_div_pos.2 M.mass_pos
  have h2 : 0 ≤ fderiv ℝ M.Y φ (M.solve φ (fderiv ℝ M.Y φ)) := by
    have h3 := DFunLike.congr_fun (K_solve hφ (fderiv ℝ M.Y φ)) (M.solve φ (fderiv ℝ M.Y φ))
    rw [← h3]
    rcases eq_or_ne (M.solve φ (fderiv ℝ M.Y φ)) 0 with h | h
    · simp [h]
    · exact (M.K_pos φ hφ _ h).le
  rw [normalResp]; linarith

theorem slipCoeff_eq' (hφ : φ ∈ M.dom) (μ : ℝ) (v : H) :
    M.slipCoeff μ φ v = M.normalResp φ - μ * (⟪v, M.coupling φ⟫ / ‖v‖) := slipCoeff_eq hφ μ v

omit [FiniteDimensional ℝ E] in
theorem turnRate_eq_turnForm (hv : ‖v‖ = 1) :
    M.turnRate μ φ v = μ * turnForm (M.sideResp φ) μ (M.coupling φ) v := by
  have h : fderiv ℝ M.X φ (M.response μ φ v) = M.coupling φ - μ • M.sideResp φ v := by
    rw [response, solve_sub, solve_smul, map_sub, map_smul, hv, div_one, coupling, sideResp_apply]
  rw [turnRate, sideCoupling, h, turnForm, hv, div_one, one_pow, div_one]

/-- A singular state exists only from the friction coefficient `onset φ` on. -/
theorem onset_le (hφ : φ ∈ M.dom) (hμ : 0 ≤ μ) (hp : M.slipCoeff μ φ v = 0) :
    M.coupling φ ≠ 0 ∧ M.onset φ ≤ μ := by
  have h1 := normalResp_pos hφ
  rw [slipCoeff_eq' hφ] at hp
  have h2 : ⟪v, M.coupling φ⟫ / ‖v‖ ≤ ‖M.coupling φ‖ :=
    div_le_of_le_mul₀ (norm_nonneg v) (norm_nonneg _) (by
      rw [mul_comm]; exact real_inner_le_norm v _)
  have h3 := mul_le_mul_of_nonneg_left h2 hμ
  have h4 : 0 < ‖M.coupling φ‖ := by
    refine (norm_nonneg _).lt_of_ne fun h ↦ ?_
    rw [← h, mul_zero] at h3
    linarith
  refine ⟨norm_pos_iff.1 h4, ?_⟩
  rw [onset, div_le_iff₀ h4]
  linarith

omit [FiniteDimensional ℝ E] in
theorem Skew.coupling_ne (h : M.Skew φ) : M.coupling φ ≠ 0 := fun h0 ↦ h 0 (by rw [h0]; simp)

/-- **Both kinds of singular states directly above the onset.** -/
theorem Skew.eventually_both (h : M.Skew φ) (hφ : φ ∈ M.dom) : ∀ᶠ μ in 𝓝[>] (M.onset φ),
    (∃ v, v ≠ 0 ∧ M.slipCoeff μ φ v = 0 ∧ 0 < M.turnRate μ φ v) ∧
      ∃ v, v ≠ 0 ∧ M.slipCoeff μ φ v = 0 ∧ M.turnRate μ φ v < 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = M.coupling φ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = M.sideResp φ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = M.normalResp φ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact normalResp_pos hφ
  have hk : 0 < ‖c‖ := by rw [hc]; exact norm_pos_iff.2 h.coupling_ne
  obtain ⟨u, hu⟩ : ∃ u, u = (‖c‖)⁻¹ • c := ⟨_, rfl⟩
  have hcu : c = ‖c‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have huu : ⟪u, u⟫ = 1 := by
    rw [hu, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  obtain ⟨z, hz⟩ : ∃ z, z = S u - ⟪S u, u⟫ • u := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by
    intro h0
    refine h ⟪S u, u⟫ ?_
    rw [← hc, ← hS]
    rw [hz, sub_eq_zero] at h0
    conv_lhs => rw [hcu, map_smul, h0, smul_comm, ← hcu]
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have huz : ⟪u, z⟫ = 0 := by
    rw [hz, inner_sub_right, real_inner_smul_right, huu, real_inner_comm]; ring
  obtain ⟨e, he⟩ : ∃ e, e = (‖z‖)⁻¹ • z := ⟨_, rfl⟩
  have hee : ⟪e, e⟫ = 1 := by
    rw [he, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have hue : ⟪u, e⟫ = 0 := by rw [he, real_inner_smul_right, huz, mul_zero]
  have hσ : ⟪S u, e⟫ ≠ 0 := by
    have h1 : S u = z + ⟪S u, u⟫ • u := by rw [hz]; abel
    rw [h1, inner_add_left, real_inner_smul_left, hue, he, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have : (‖z‖)⁻¹ * ‖z‖ ^ 2 + ⟪S u, u⟫ * 0 = ‖z‖ := by field_simp; ring
    rw [this]; exact hzn.ne'
  have hsym : ⟪S e, u⟫ = ⟪S u, e⟫ := by rw [hS]; exact sideResp_symm hφ e u
  have hon : M.onset φ = A / ‖c‖ := by rw [onset, ← hA, ← hc]
  have hon0 : 0 < A / ‖c‖ := by positivity
  rw [hon]
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] (A / ‖c‖)) (𝓝 (A / ‖c‖)) := nhdsWithin_le_nhds
  have hq : Tendsto (fun μ ↦ A / (μ * ‖c‖)) (𝓝[>] (A / ‖c‖)) (𝓝 1) := by
    have := (tendsto_const_nhds (x := A)).div (hid.mul_const ‖c‖) (by positivity)
    rwa [show A / (A / ‖c‖ * ‖c‖) = 1 by field_simp] at this
  have hq1 : ∀ᶠ μ in 𝓝[>] (A / ‖c‖), A / (μ * ‖c‖) < 1 := by
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have hμ : A / ‖c‖ < μ := hμ
    rw [div_lt_one (mul_pos (hon0.trans hμ) hk)]
    rwa [div_lt_iff₀ hk] at hμ
  have key := eventually_turn_sign (k := fun _ ↦ ‖c‖) (D := fun _ ↦ ⟪S u, u⟫ - ⟪S e, e⟫)
    (σ := fun _ ↦ ⟪S u, e⟫) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hid hq hq1 hk
    hon0 hσ
  filter_upwards [key, self_mem_nhdsWithin] with μ h1 hμ
  have hμ0 : 0 < μ := hon0.trans hμ
  have state {β : ℝ} (hβ : (A / (μ * ‖c‖)) ^ 2 + β ^ 2 = 1) :
      (A / (μ * ‖c‖)) • u + β • e ≠ 0 ∧ M.slipCoeff μ φ ((A / (μ * ‖c‖)) • u + β • e) = 0 ∧
      M.turnRate μ φ ((A / (μ * ‖c‖)) • u + β • e) = μ * (‖c‖ * β * (‖c‖ * β -
        μ * (A / (μ * ‖c‖) * β * (⟪S u, u⟫ - ⟪S e, e⟫) -
          ((A / (μ * ‖c‖)) ^ 2 - β ^ 2) * ⟪S u, e⟫))) := by
    obtain ⟨q, hq⟩ : ∃ q, q = A / (μ * ‖c‖) := ⟨_, rfl⟩
    rw [← hq] at hβ ⊢
    have heu : ⟪e, u⟫ = 0 := by rw [real_inner_comm, hue]
    have hv1 : ‖q • u + β • e‖ = 1 := by
      have h2 : ⟪q • u + β • e, q • u + β • e⟫ = 1 := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu,
          hee, hue, heu]
        linarith
      rw [real_inner_self_eq_norm_sq] at h2
      have h3 : (‖q • u + β • e‖ - 1) * (‖q • u + β • e‖ + 1) = 0 := by linarith
      linarith [(mul_eq_zero.1 h3).resolve_right (by linarith [norm_nonneg (q • u + β • e)])]
    refine ⟨norm_ne_zero_iff.1 (by rw [hv1]; norm_num), ?_, ?_⟩
    · rw [slipCoeff_eq' hφ, hv1, ← hA, ← hc]
      nth_rw 1 [hcu]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, huu, heu]
      rw [hq]; field_simp; ring
    · rw [turnRate_eq_turnForm hv1, ← hc, ← hS]
      conv_lhs => rw [hcu]
      rw [turnForm_eq S μ ‖c‖ q β huu hue hsym hβ]
  obtain ⟨-, ⟨β, b1, -, b2⟩, β', b3, -, b4⟩ := h1
  obtain ⟨p1, p2, p3⟩ := state b1
  obtain ⟨p4, p5, p6⟩ := state b3
  exact ⟨⟨_, p1, p2, by rw [p3]; exact mul_pos hμ0 b2⟩,
    ⟨_, p4, p5, by rw [p6]; exact mul_neg_of_pos_of_neg hμ0 b4⟩⟩

theorem continuousAt_onset (hφ : φ ∈ M.dom) (hc : M.coupling φ ≠ 0) : ContinuousAt M.onset φ := by
  have h1 : ContDiffAt ℝ 1 (fun φ ↦ M.solve φ (fderiv ℝ M.Y φ)) φ :=
    contDiffAt_solve (q := id) hφ contDiffAt_id (contDiffAt_dY hφ)
  exact ((contDiffAt_const.add ((contDiffAt_dY hφ).clm_apply h1)).continuousAt).div
    ((contDiffAt_dX hφ).clm_apply h1).continuousAt.norm (norm_ne_zero_iff.2 hc)

/-- **In space the critical friction coefficient is the smallest one with the paradox.** The left side
is the infimum of the friction coefficients for which the contact force turns some singular state towards
the paradox, so that it diverges (`exists_diverging_slipMotion`). -/
theorem sInf_attracting_eq (hne : M.dom.Nonempty) (hd : M.dom ⊆ closure {φ ∈ M.dom | M.Skew φ}) :
    sInf {μ | 0 < μ ∧ ∃ φ ∈ M.dom, ∃ v, v ≠ 0 ∧ M.slipCoeff μ φ v = 0 ∧ 0 < M.turnRate μ φ v} =
      sInf (M.onset '' {φ ∈ M.dom | M.coupling φ ≠ 0}) := by
  have hon {φ : E} (hφ : φ ∈ M.dom) (hc : M.coupling φ ≠ 0) : 0 < M.onset φ :=
    div_pos (normalResp_pos hφ) (norm_pos_iff.2 hc)
  -- friction coefficients of the first set directly above the onset of every shape
  have key {φ : E} (hφ : φ ∈ M.dom) (hc : M.coupling φ ≠ 0) {μ' : ℝ} (hμ' : M.onset φ < μ') :
      ∃ μ < μ', 0 < μ ∧ ∃ φ ∈ M.dom, ∃ v, v ≠ 0 ∧ M.slipCoeff μ φ v = 0 ∧ 0 < M.turnRate μ φ v := by
    obtain ⟨φ', h1, h2, h3⟩ := mem_closure_iff_nhds.1 (hd hφ) _
      ((continuousAt_onset hφ hc).eventually_lt_const hμ')
    obtain ⟨μ, ⟨⟨v, h4⟩, -⟩, h5⟩ :=
      ((h3.eventually_both h2).and (Ioo_mem_nhdsGT (show M.onset φ' < μ' from h1))).exists
    exact ⟨μ, h5.2, (hon h2 h3.coupling_ne).trans h5.1, φ', h2, v, h4⟩
  obtain ⟨φ₀, h0⟩ := hne
  obtain ⟨φ₁, -, h1, h2⟩ := mem_closure_iff_nhds.1 (hd h0) univ univ_mem
  have hb1 : BddBelow {μ | 0 < μ ∧ ∃ φ ∈ M.dom, ∃ v, v ≠ 0 ∧ M.slipCoeff μ φ v = 0 ∧
      0 < M.turnRate μ φ v} := ⟨0, fun μ h ↦ h.1.le⟩
  have hb2 : BddBelow (M.onset '' {φ ∈ M.dom | M.coupling φ ≠ 0}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨φ, h, rfl⟩
    exact (hon h.1 h.2).le
  refine le_antisymm (le_csInf ⟨_, φ₁, ⟨h1, h2.coupling_ne⟩, rfl⟩ ?_) (le_csInf ?_ ?_)
  · rintro _ ⟨φ, h, rfl⟩
    refine le_of_forall_gt_imp_ge_of_dense fun μ' hμ' ↦ ?_
    obtain ⟨μ, h3, h4⟩ := key h.1 h.2 hμ'
    exact (csInf_le hb1 h4).trans h3.le
  · obtain ⟨μ, -, h3⟩ := key h1 h2.coupling_ne (lt_add_one _)
    exact ⟨μ, h3⟩
  · rintro μ ⟨h3, φ, h4, v, -, h5, -⟩
    obtain ⟨h6, h7⟩ := onset_le h4 h3.le h5
    exact (csInf_le hb2 ⟨φ, ⟨h4, h6⟩, rfl⟩).trans h7

end SpatialMechanism

end LeanPainleve
