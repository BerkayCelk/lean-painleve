import LeanPainleve.FiniteForce

/-!
# A mechanism with bounded forces only

A mechanism with one shape variable for which the paradox appears at every friction coefficient
`0 < μ < 1 / 2`. The normal force of a slip motion with bounded shape never diverges, but for every
such `μ` there are slip motions that reach a state with `slipCoeff = slipLoad = 0` in finite time
with a bounded force. So these two kinds of motion are independent of each other. The mechanism is
given by functions `X`, `Y`, `K`; it is not derived from a linkage.
-/

namespace LeanPainleve

open Real Set Filter Topology

set_option maxSynthPendingDepth 3 in
/-- Height `φ`, inertia `exp φ`, and a horizontal position with `X' = -(1 + exp φ) (2 + exp φ)`. -/
noncomputable def expMechanism : Mechanism ℝ where
  mass := 1
  X φ := -(2 * φ + 3 * exp φ + exp φ ^ 2 / 2)
  Y φ := φ
  K φ := exp φ • ContinuousLinearMap.mul ℝ ℝ
  mass_pos := one_pos
  smooth_X := by fun_prop
  smooth_Y := by fun_prop
  smooth_K := contDiff_exp.smul contDiff_const
  K_symm φ w e := by simp [mul_comm]
  K_pos φ w hw := by
    have := mul_self_pos.2 hw
    simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
    positivity

namespace expMechanism

theorem dX (φ : ℝ) : fderiv ℝ expMechanism.X φ 1 = -((1 + exp φ) * (2 + exp φ)) := by
  have h : HasDerivAt expMechanism.X
      (-(2 * 1 + 3 * exp φ + 2 * exp φ ^ (2 - 1) * exp φ / 2)) φ :=
    ((((hasDerivAt_id φ).const_mul 2).add ((hasDerivAt_exp φ).const_mul 3)).add
      (((hasDerivAt_exp φ).pow 2).div_const 2)).neg.congr_deriv (by norm_num)
  rw [fderiv_apply_one_eq_deriv, h.deriv]
  norm_num
  ring

theorem dY : fderiv ℝ expMechanism.Y = fun _ ↦ ContinuousLinearMap.id ℝ ℝ :=
  funext fun _ ↦ fderiv_id

theorem k_eq (φ : ℝ) : expMechanism.k φ = exp φ := by simp [Mechanism.k, expMechanism]

set_option maxSynthPendingDepth 3 in
theorem dK (φ : ℝ) : fderiv ℝ expMechanism.K φ 1 1 1 = exp φ := by
  have h : HasDerivAt expMechanism.K (exp φ • ContinuousLinearMap.mul ℝ ℝ) φ :=
    (hasDerivAt_exp φ).smul_const _
  rw [fderiv_apply_one_eq_deriv, h.deriv]
  simp

theorem β_eq (φ : ℝ) : expMechanism.β φ = 1 / 2 := by
  have h := (exp_pos φ).ne'
  rw [Mechanism.β, dK, k_eq, dY]
  simp only [fderiv_const_apply, ContinuousLinearMap.id_apply, zero_apply]
  field_simp
  ring

theorem slipLoad_eq (g φ w : ℝ) : expMechanism.slipLoad g φ w = -g + 1 / 2 * w ^ 2 := by
  rw [Mechanism.slipLoad_real, β_eq]

theorem slipCoeff_eq (μ φ : ℝ) :
    expMechanism.slipCoeff μ φ = (1 + exp φ) * (1 - μ * (2 + exp φ)) * exp (-φ) := by
  have h := (exp_pos φ).ne'
  rw [Mechanism.slipCoeff_real, dX, dY, k_eq, exp_neg]
  change 1 / 1 + _ = _
  simp only [ContinuousLinearMap.id_apply]
  field_simp
  ring

theorem slipCoeff_eq_zero_iff (μ φ : ℝ) :
    expMechanism.slipCoeff μ φ = 0 ↔ μ * (2 + exp φ) = 1 := by
  have h1 := exp_pos φ
  have h2 := exp_pos (-φ)
  rw [slipCoeff_eq, mul_eq_zero, mul_eq_zero, or_iff_left h2.ne', or_iff_right (by linarith),
    sub_eq_zero, eq_comm]

/-- Rate of `slipCoeff` where it vanishes. -/
theorem fderiv_slipCoeff {μ φ : ℝ} (h : μ * (2 + exp φ) = 1) (w : ℝ) :
    fderiv ℝ (expMechanism.slipCoeff μ) φ w = -(μ * (1 + exp φ)) * w := by
  have h1 : HasDerivAt (expMechanism.slipCoeff μ)
      ((exp φ * (1 - μ * (2 + exp φ)) + (1 + exp φ) * -(μ * exp φ)) * exp (-φ) +
        (1 + exp φ) * (1 - μ * (2 + exp φ)) * (exp (-φ) * -1)) φ := by
    rw [funext (slipCoeff_eq μ)]
    exact (((hasDerivAt_exp φ).const_add 1).mul
      ((((hasDerivAt_exp φ).const_add 2).const_mul μ).const_sub 1)).mul (hasDerivAt_neg φ).exp
  have h2 : exp φ * exp (-φ) = 1 := by rw [← exp_add]; simp
  rw [Mechanism.apply_real, fderiv_apply_one_eq_deriv, h1.deriv, h]
  linear_combination (-(1 + exp φ) * μ * w) * h2

theorem response_eq {μ φ : ℝ} (h : μ * (2 + exp φ) = 1) : expMechanism.response μ φ = -1 := by
  have h1 := (exp_pos φ).ne'
  rw [Mechanism.response_real, dX, dY, k_eq, div_eq_iff h1]
  simp only [ContinuousLinearMap.id_apply]
  linear_combination (-(1 + exp φ)) * h

theorem fderiv_slipLoad {μ φ : ℝ} (h : μ * (2 + exp φ) = 1) (g w : ℝ) :
    fderiv ℝ (expMechanism.slipLoad g φ) w (expMechanism.response μ φ) = -w := by
  rw [Mechanism.fderiv_slipLoad_real, β_eq, response_eq h]
  ring

theorem smooth_X' : ContDiff ℝ 3 expMechanism.X := by unfold expMechanism; fun_prop

theorem smooth_Y' : ContDiff ℝ 3 expMechanism.Y := by unfold expMechanism; fun_prop

set_option maxSynthPendingDepth 3 in
theorem smooth_K' : ContDiff ℝ 2 expMechanism.K := contDiff_exp.smul contDiff_const

/-- Rate of `slipLoad` without contact force. -/
theorem fderiv_slipLoad_drift (g φ w v : ℝ) :
    fderiv ℝ (fun x : (ℝ × ℝ) × ℝ ↦ expMechanism.slipLoad g x.1.1 x.1.2) ((φ, w), v)
      (expMechanism.drift ((φ, w), v)) = -(w ^ 3 / 2) := by
  have h0 : expMechanism.solve φ (expMechanism.inertial φ w) = w ^ 2 / 2 := by
    have h1 := (exp_pos φ).ne'
    have h2 : fderiv ℝ expMechanism.K φ w = w • fderiv ℝ expMechanism.K φ 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [Mechanism.solve_real, k_eq, Mechanism.inertial_apply, Mechanism.apply_real₂ (_) w w, h2,
      smul_apply, smul_apply, Mechanism.apply_real₂, dK, smul_eq_mul]
    field_simp
    ring
  have h2 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ ↦ expMechanism.slipLoad g x.1.1 x.1.2)
      (((1 / 2 : ℝ) * (2 * w)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))) ((φ, w), v) := by
    have h3 := ((((hasDerivAt_pow 2 w).const_mul (1 / 2)).const_add (-g)).congr_deriv
      (by simp : _ = (1 / 2 : ℝ) * (2 * w))).comp_hasFDerivAt ((φ, w), v)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
    exact h3.congr_of_eventuallyEq (.of_forall fun x ↦ slipLoad_eq g x.1.1 x.1.2)
  rw [h2.fderiv]
  simp only [Mechanism.drift, h0, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- For `0 < μ < 1 / 2` some state has no consistent slip contact. -/
theorem exists_inconsistent {g μ : ℝ} (hg : 0 < g) (h0 : 0 < μ) :
    ∃ φ w, ¬ ∃ a aₜ aₙ N F, expMechanism.SlipContact g μ φ w a aₜ aₙ N F := by
  refine ⟨log (1 / μ), 0, ?_⟩
  rw [Mechanism.exists_slipContact_iff, slipLoad_eq, slipCoeff_eq, exp_log (by positivity)]
  have h1 : 1 - μ * (2 + 1 / μ) = -(2 * μ) := by field_simp; ring
  rw [h1]
  have h2 : 0 < (1 + 1 / μ) * (2 * μ) * exp (-log (1 / μ)) := by positivity
  push Not
  constructor
  · linarith
  · linarith

/-- The normal force of a slip motion with bounded shape never diverges. -/
theorem not_diverging {g μ : ℝ} (hg : 0 < g) (h0 : 0 ≤ μ) {φ w v N : ℝ → ℝ} {t₀ T R : ℝ}
    (hT : t₀ < T) (h : expMechanism.SlipMotion g μ φ w v N t₀ T) (hR : ∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) :
    ¬ Tendsto N (𝓝[<] T) atTop := by
  intro hN
  obtain ⟨φ₁, w₁, -, -, h1, h2, h3⟩ := h.exists_limit smooth_X' smooth_Y' smooth_K' h0 hT hR hN
  rw [slipCoeff_eq_zero_iff] at h1
  rw [slipLoad_eq] at h2
  rw [fderiv_slipLoad h1, fderiv_slipCoeff h1] at h3
  have hμ : 0 < μ := by
    rcases h0.eq_or_lt with h | h
    · simp [← h] at h1
    · exact h
  nlinarith

/-- **Bounded force.** For every `0 < μ < 1 / 2` there are slip motions that reach a state with
`slipCoeff = slipLoad = 0` in finite time while the normal force stays close to a positive value. -/
theorem exists_finite {g μ : ℝ} (hg : 0 < g) (h0 : 0 < μ) (h1 : μ < 1 / 2) :
    ∃ N₀ > 0, ∀ ε, 0 < ε → ε ≤ N₀ → ∃ (φ w v N : ℝ → ℝ) (T : ℝ), 0 < T ∧
      expMechanism.SlipMotion g μ φ w v N 0 T ∧ (∀ t ∈ Ioo 0 T, |N t - N₀| < ε) ∧
      ∃ φ₁ w₁, Tendsto φ (𝓝[<] T) (𝓝 φ₁) ∧ Tendsto w (𝓝[<] T) (𝓝 w₁) ∧
        expMechanism.slipCoeff μ φ₁ = 0 ∧ expMechanism.slipLoad g φ₁ w₁ = 0 := by
  have h2 : 0 < 1 / μ - 2 := by
    rw [sub_pos, lt_div_iff₀ h0]; linarith
  obtain ⟨φ, hφ⟩ : ∃ φ, μ * (2 + exp φ) = 1 := by
    refine ⟨log (1 / μ - 2), ?_⟩
    rw [exp_log h2]
    field_simp
    ring
  obtain ⟨w, hw, hw2⟩ : ∃ w, 0 < w ∧ w ^ 2 = 2 * g :=
    ⟨√(2 * g), by positivity, sq_sqrt (by positivity)⟩
  have h3 := exp_pos φ
  refine ⟨w ^ 2 / (2 * μ), by positivity, fun ε hε hεN ↦ ?_⟩
  obtain ⟨V, -, ⟨x, hx, hx1, hx2⟩, key⟩ := Mechanism.exists_finite_slipMotion (M := expMechanism)
    (g := g) (μ := μ) (φ := φ) (w := w) (v₀ := -1) smooth_X' smooth_Y' smooth_K'
    ((slipCoeff_eq_zero_iff μ φ).2 hφ) (by rw [slipLoad_eq, hw2]; ring)
    (by rw [fderiv_slipLoad hφ, fderiv_slipCoeff hφ]; nlinarith)
    (by rw [fderiv_slipCoeff hφ, neg_mul, neg_lt_zero]; positivity)
    (N₀ := w ^ 2 / (2 * μ)) (by
      rw [fderiv_slipLoad hφ, fderiv_slipCoeff hφ, fderiv_slipLoad_drift]
      have h4 : -w - -(μ * (1 + exp φ)) * w = -(μ * w) := by linear_combination w * hφ
      rw [h4]
      field_simp) (by norm_num) hε hεN univ_mem
  obtain ⟨φ', w', v, N, T, hT, k1, -, k2, y, k3, k4, k5⟩ := key x hx hx1 hx2
  exact ⟨φ', w', v, N, T, hT, k1, fun t ht ↦ (k2 t ht).2.2, y.1.1, y.1.2,
    ((continuous_fst.fst.tendsto y).comp k3), ((continuous_fst.snd.tendsto y).comp k3), k4, k5⟩

end expMechanism

end LeanPainleve
