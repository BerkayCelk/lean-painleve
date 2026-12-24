import LeanPainleve.GapLoss
import LeanPainleve.SingularFlow

/-!
# Slip motions of a mechanism with a diverging force

A `JamState` is a condition at one instant. Here we show that it produces motions in time: close to
every such state there is a slip motion whose normal force tends to infinity in finite time.
Together with `exists_jamState_of_pos` this gives motions with a diverging force for friction
coefficients arbitrarily close to the smallest one at which the paradox appears.
-/

namespace LeanPainleve

open Real Set Filter Topology

namespace Mechanism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Slip motion of a mechanism during the open time interval `(t₀, T)`: `P` stays on the floor and
slides in the negative direction, and at every instant the accelerations are the derivatives of the
velocities and satisfy the dynamics and the contact conditions with normal acceleration `0`. `w` is
the shape velocity, `v` the velocity of `P` along the floor. -/
structure SlipMotion (M : Mechanism E) (g μ : ℝ) (φ w : ℝ → E) (v N : ℝ → ℝ) (t₀ T : ℝ) :
    Prop where
  shape : ∀ t ∈ Ioo t₀ T, HasDerivAt φ (w t) t
  sliding : ∀ t ∈ Ioo t₀ T, v t < 0
  contact : ∀ t ∈ Ioo t₀ T, ∃ a aₜ F, HasDerivAt w a t ∧ HasDerivAt v aₜ t ∧
    M.SlipContact g μ (φ t) (w t) a aₜ 0 (N t) F

/-- The normal force of some slip motion tends to infinity in finite time. -/
def ForceDiverges (M : Mechanism E) (g μ : ℝ) : Prop :=
  ∃ φ w v N t₀ T, t₀ < T ∧ M.SlipMotion g μ φ w v N t₀ T ∧ Tendsto N (𝓝[<] T) atTop

variable [FiniteDimensional ℝ E] (M : Mechanism E) {g μ μ₀ : ℝ} {φ φ₀ w w₀ v : E}

theorem contDiff_inverse_K : ContDiff ℝ 1 fun φ ↦ (M.K φ).inverse := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine contDiff_iff_contDiffAt.2 fun φ ↦ ?_
  obtain ⟨e, he⟩ := M.K_isInvertible φ
  have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) e
  rw [he] at h1
  exact h1.comp φ M.smooth_K.contDiffAt

theorem contDiff_solve₂ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {q : G → E}
    {f : G → E →L[ℝ] ℝ} (hq : ContDiff ℝ 1 q) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 fun x ↦ M.solve (q x) (f x) :=
  (M.contDiff_inverse_K.comp hq).clm_apply hf

set_option maxSynthPendingDepth 3 in
theorem contDiff_inertial (hK : ContDiff ℝ 2 M.K) :
    ContDiff ℝ 1 fun x : E × E ↦ M.inertial x.1 x.2 := by
  have hK1 : ContDiff ℝ 1 fun x : E × E ↦ fderiv ℝ M.K x.1 :=
    (hK.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst
  refine contDiff_clm_apply_iff.2 fun e ↦ ?_
  simp only [inertial_apply]
  exact (((hK1.clm_apply contDiff_snd).clm_apply contDiff_snd).clm_apply contDiff_const).sub
    ((((hK1.clm_apply contDiff_const).clm_apply contDiff_snd).clm_apply contDiff_snd).div_const 2)

theorem contDiff_slipCoeff_vec (μ : ℝ) : ContDiff ℝ 1 (M.slipCoeff μ) := by
  rw [funext (M.slipCoeff_eq_add μ)]
  exact M.contDiff_coeffA.add (contDiff_const.mul M.contDiff_coeffQ)

omit [FiniteDimensional ℝ E] in
theorem contDiff_second {f : E → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 1 fun x : E × E ↦ fderiv ℝ (fderiv ℝ f) x.1 x.2 x.2 :=
  ((((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).comp
    contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd

theorem contDiff_slipLoad (g : ℝ) (hY : ContDiff ℝ 3 M.Y) (hK : ContDiff ℝ 2 M.K) :
    ContDiff ℝ 1 fun x : E × E ↦ M.slipLoad g x.1 x.2 :=
  (contDiff_const.add ((M.contDiff_fderiv_Y.comp contDiff_fst).clm_apply
    (M.contDiff_solve₂ contDiff_fst (M.contDiff_inertial hK)))).sub (contDiff_second hY)

omit [FiniteDimensional ℝ E] in
theorem fderiv_slipLoad_vel (hb : ContDiff ℝ 1 fun x : E × E ↦ M.slipLoad g x.1 x.2) (φ w G : E) :
    fderiv ℝ (fun x : E × E ↦ M.slipLoad g x.1 x.2) (φ, w) (0, G) =
      fderiv ℝ (M.slipLoad g φ) w G := by
  have h := (hb.differentiable (by norm_num) (φ, w)).hasFDerivAt.comp w
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) φ w)
  exact (DFunLike.congr_fun h.fderiv G).symm

/-- Velocity of the state `((φ, w), v)` during slip without contact force. -/
noncomputable def drift (x : (E × E) × ℝ) : (E × E) × ℝ :=
  ((x.1.2, -M.solve x.1.1 (M.inertial x.1.1 x.1.2)),
    fderiv ℝ M.X x.1.1 (M.solve x.1.1 (M.inertial x.1.1 x.1.2)) -
      fderiv ℝ (fderiv ℝ M.X) x.1.1 x.1.2 x.1.2)

/-- Change of the velocity of the state per unit of normal force, up to sign. -/
noncomputable def kick (μ : ℝ) (x : (E × E) × ℝ) : (E × E) × ℝ :=
  ((0, M.response μ x.1.1), -(μ / M.mass + fderiv ℝ M.X x.1.1 (M.response μ x.1.1)))

theorem contDiff_response (μ : ℝ) : ContDiff ℝ 1 (M.response μ) :=
  M.contDiff_solve₂ contDiff_id (M.contDiff_fderiv_Y.add (M.contDiff_fderiv_X.const_smul μ))

theorem contDiff_drift (hX : ContDiff ℝ 3 M.X) (hK : ContDiff ℝ 2 M.K) : ContDiff ℝ 1 M.drift := by
  have hs : ContDiff ℝ 1 fun x : (E × E) × ℝ ↦ M.solve x.1.1 (M.inertial x.1.1 x.1.2) :=
    (M.contDiff_solve₂ contDiff_fst (M.contDiff_inertial hK)).comp contDiff_fst
  exact (contDiff_fst.snd.prodMk hs.neg).prodMk
    (((M.contDiff_fderiv_X.comp contDiff_fst.fst).clm_apply hs).sub
      ((contDiff_second hX).comp contDiff_fst))

theorem contDiff_kick (μ : ℝ) : ContDiff ℝ 1 (M.kick μ) := by
  have hG : ContDiff ℝ 1 fun x : (E × E) × ℝ ↦ M.response μ x.1.1 :=
    (M.contDiff_response μ).comp contDiff_fst.fst
  exact (contDiff_const.prodMk hG).prodMk
    (contDiff_const.add ((M.contDiff_fderiv_X.comp contDiff_fst.fst).clm_apply hG)).neg

theorem fderiv_slipCoeff_state (μ : ℝ) (x v : (E × E) × ℝ) :
    fderiv ℝ (fun x : (E × E) × ℝ ↦ M.slipCoeff μ x.1.1) x v =
      fderiv ℝ (M.slipCoeff μ) x.1.1 v.1.1 := by
  have h1 := (((M.contDiff_slipCoeff_vec μ).differentiable (by norm_num) x.1.1).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fst).fderiv
  exact DFunLike.congr_fun h1 v

theorem fderiv_slipLoad_state (hY : ContDiff ℝ 3 M.Y) (hK : ContDiff ℝ 2 M.K) (g μ : ℝ)
    (x : (E × E) × ℝ) : fderiv ℝ (fun x : (E × E) × ℝ ↦ M.slipLoad g x.1.1 x.1.2) x (M.kick μ x) =
      fderiv ℝ (M.slipLoad g x.1.1) x.1.2 (M.response μ x.1.1) := by
  have hb := M.contDiff_slipLoad g hY hK
  have h1 := ((hb.differentiable (by norm_num) x.1).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).fderiv
  refine (DFunLike.congr_fun h1 (M.kick μ x)).trans ?_
  rw [← M.fderiv_slipLoad_vel hb]
  rfl

attribute [local irreducible] slipCoeff slipLoad response solve inertial

/-- **From a jam state to a motion.** Close to every jam state, and for every initial sliding
velocity, there is a slip motion whose normal force tends to infinity in finite time. -/
theorem JamState.exists_slipMotion {M : Mechanism E} (h : M.JamState g μ φ w)
    (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y) (hK : ContDiff ℝ 2 M.K) {v₀ : ℝ} (hv₀ : v₀ < 0)
    {U : Set ((E × E) × ℝ)} (hU : U ∈ 𝓝 ((φ, w), v₀)) :
    ∃ (φ' w' : ℝ → E) (v N : ℝ → ℝ) (T : ℝ), 0 < T ∧ M.SlipMotion g μ φ' w' v N 0 T ∧
      (∀ t ∈ Ioo 0 T, ((φ' t, w' t), v t) ∈ U ∧ 0 < M.slipCoeff μ (φ' t)) ∧
      Tendsto N (𝓝[<] T) atTop := by
  obtain ⟨T, x, N, hT, hx, hN⟩ := exists_singular_motion (x₀ := ((φ, w), v₀))
    (P := fun x : (E × E) × ℝ ↦ M.slipCoeff μ x.1.1) (b := fun x ↦ M.slipLoad g x.1.1 x.1.2)
    ((M.contDiff_slipCoeff_vec μ).comp contDiff_fst.fst)
    ((M.contDiff_slipLoad g hY hK).comp contDiff_fst) (M.contDiff_drift hX hK) (M.contDiff_kick μ)
    (fun x ↦ by rw [fderiv_slipCoeff_state]; exact map_zero _) h.coeff_eq h.load_eq
    (by rw [fderiv_slipCoeff_state, M.fderiv_slipLoad_state hY hK]; exact h.rate_lt)
    (by rw [M.fderiv_slipLoad_state hY hK]; exact h.rate_neg)
    (inter_mem hU ((continuous_snd.tendsto ((φ, w), v₀)).eventually_lt_const hv₀))
  refine ⟨fun t ↦ (x t).1.1, fun t ↦ (x t).1.2, fun t ↦ (x t).2, N, T, hT,
    ⟨fun t ht ↦ ?_, fun t ht ↦ (hx t ht).1.2, fun t ht ↦ ?_⟩,
    fun t ht ↦ ⟨(hx t ht).1.1, (hx t ht).2.1⟩, hN⟩
  · obtain ⟨-, -, -, -, hd⟩ := hx t ht
    refine (((ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.fst ℝ (E × E) ℝ)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    simp [drift, kick]
  · obtain ⟨-, -, hN0, he, hd⟩ := hx t ht
    have hdyn := dynamics_slip M g μ (x t).1.1 (x t).1.2 (N t)
    rw [he] at hdyn
    refine ⟨_, _, _, ?_, ?_, hdyn, rfl, hN0.le, le_rfl, mul_zero _⟩
    · refine (((ContinuousLinearMap.snd ℝ E E).comp
        (ContinuousLinearMap.fst ℝ (E × E) ℝ)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
      simp only [drift, kick, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst]
      abel
    · refine ((ContinuousLinearMap.snd ℝ (E × E) ℝ).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
      simp only [drift, kick, ContinuousLinearMap.coe_snd', Prod.snd_sub, Prod.smul_snd, map_neg, map_add,
        map_smul, smul_eq_mul]
      ring

theorem JamState.forceDiverges {M : Mechanism E} (h : M.JamState g μ φ w)
    (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y) (hK : ContDiff ℝ 2 M.K) :
    M.ForceDiverges g μ := by
  obtain ⟨φ', w', v, N, T, hT, h1, -, h2⟩ :=
    h.exists_slipMotion hX hY hK (v₀ := -1) (by norm_num) univ_mem
  exact ⟨φ', w', v, N, 0, T, hT, h1, h2⟩

/-- **Diverging force without a gap.** Under the assumptions of `exists_jamState_of_pos`, there are
slip motions with a diverging normal force for friction coefficients above `μ₀` and arbitrarily
close to it. The shape stays close to `φ₀` during these motions. -/
theorem exists_diverging_slipMotion (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y)
    (hK : ContDiff ℝ 2 M.K) (hμ₀ : 0 < μ₀) (hmin : ∀ᶠ φ in 𝓝 φ₀, 0 ≤ M.slipCoeff μ₀ φ)
    (h₀ : M.slipCoeff μ₀ φ₀ = 0) {H : E →L[ℝ] E →L[ℝ] ℝ}
    (hH : HasFDerivAt (fderiv ℝ (M.slipCoeff μ₀)) H φ₀) (hpos : 0 < H w₀ w₀)
    (hw : fderiv ℝ (M.slipLoad 0 φ₀) w₀ (M.response μ₀ φ₀) = 0)
    (hv : fderiv ℝ (M.slipLoad 0 φ₀) v (M.response μ₀ φ₀) ≠ 0) (hB : 0 < M.slipLoad 0 φ₀ w₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Ioo μ₀ (μ₀ + ε), ∀ g, 0 < g → ∃ (φ w : ℝ → E) (v N : ℝ → ℝ) (T : ℝ), 0 < T ∧
      M.SlipMotion g μ φ w v N 0 T ∧ (∀ t ∈ Ioo 0 T, φ t ∈ Metric.ball φ₀ ε) ∧
      Tendsto N (𝓝[<] T) atTop := by
  obtain ⟨μ, hμ, φ, hφ, h⟩ := M.exists_jamState_of_pos hμ₀ hmin h₀ hH hpos hw hv hB hε
  refine ⟨μ, hμ, fun g hg ↦ ?_⟩
  obtain ⟨w, hw⟩ := h g hg
  have hU : {x : (E × E) × ℝ | x.1.1 ∈ Metric.ball φ₀ ε} ∈ 𝓝 ((φ, w), (-1 : ℝ)) :=
    (continuous_fst.fst.tendsto ((φ, w), (-1 : ℝ))).eventually (Metric.isOpen_ball.mem_nhds hφ)
  obtain ⟨φ', w', v', N, T, hT, h1, h2, h3⟩ :=
    hw.exists_slipMotion hX hY hK (by norm_num) hU
  exact ⟨φ', w', v', N, T, hT, h1, fun t ht ↦ (h2 t ht).1, h3⟩

end Mechanism

end LeanPainleve
