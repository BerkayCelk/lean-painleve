import LeanPainleve.StiffLimit
import LeanPainleve.SpatialMotion
import LeanPainleve.MechanismImpact

/-!
# A compliant floor

The floor is a spring: at height `y < 0` of the contact point `P` the normal force is `k * (-y)`. Then
a slip motion starts at every state, also at paradoxical ones. For `slipCoeff < 0` and
`slipLoad < 0` it stops the slip after a time that tends to zero for `k → ∞`, although `P` starts
without normal velocity. This is the impact without collision, obtained from a floor of finite
stiffness.
-/

namespace LeanPainleve

open Real Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

/-- Local existence for a locally Lipschitz vector field. -/
theorem exists_solution_of_lipschitz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : F → F} {x₀ : F} {K : ℝ≥0} {s : Set F} (hs : s ∈ 𝓝 x₀)
    (hf : LipschitzOnWith K f s) :
    ∃ (α : ℝ → F) (ε : ℝ), 0 < ε ∧ α 0 = x₀ ∧ ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (f (α t)) t := by
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  have hl := hf.mono hball
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ‖f x₀‖ + K * a + 1 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have hb : ∀ x ∈ closedBall x₀ a, ‖f x‖ ≤ L := fun x hx ↦ by
    have h1 := hl.dist_le_mul x hx x₀ (mem_closedBall_self ha.le)
    rw [dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' (f x) (f x₀)
    have h3 : (K : ℝ) * dist x x₀ ≤ K * a := by gcongr; exact hx
    linarith
  have hε : 0 < a / L := div_pos ha hL0
  have h0 : (0 : ℝ) ∈ Icc (-(a / L)) (a / L) := ⟨by linarith, hε.le⟩
  have hpl : IsPicardLindelof (fun _ ↦ f) (⟨0, h0⟩ : Icc (-(a / L)) (a / L)) x₀ ⟨a, ha.le⟩ 0
      ⟨L, hL0.le⟩ K := by
    refine IsPicardLindelof.of_time_independent hb hl ?_
    have h1 : L * (a / L) = a := mul_div_cancel₀ _ hL0.ne'
    change L * max (a / L - 0) (0 - -(a / L)) ≤ a - 0
    rw [sub_zero, sub_zero, zero_sub, neg_neg, max_self, h1]
  obtain ⟨α, h1, h2⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, a / L, hε, h1, fun t ht ↦
    (h2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

namespace SpatialMechanism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Slip in the negative direction on a floor of stiffness `k` during the time interval `(0, T)`. The
height of `P` is `y`, its vertical velocity `z`, and the normal force is `k * max 0 (-y)`. -/
structure CompliantSlip (M : SpatialMechanism E ℝ) (g μ k : ℝ) (φ w : ℝ → E) (v y z : ℝ → ℝ)
    (T : ℝ) : Prop where
  continuousOn : ContinuousOn (fun t ↦ (((φ t, w t), v t), (y t, z t))) (Ico 0 T)
  mem_dom : ∀ t ∈ Ico 0 T, φ t ∈ M.dom
  sliding : ∀ t ∈ Ico 0 T, v t < 0
  shape : ∀ t ∈ Ioo 0 T, HasDerivAt φ (w t) t
  height : ∀ t ∈ Ioo 0 T, HasDerivAt y (z t) t
  dynamics : ∀ t ∈ Ioo 0 T, ∃ a aₜ aₙ, HasDerivAt w a t ∧ HasDerivAt v aₜ t ∧ HasDerivAt z aₙ t ∧
    M.Dynamics g (φ t) (w t) a aₜ aₙ (k * max 0 (-y t)) (μ * (k * max 0 (-y t)))

variable [FiniteDimensional ℝ E] {M : SpatialMechanism E ℝ} {g μ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem friction_of_neg {v : ℝ} (hv : v < 0) (μ N : ℝ) : -((μ * N / ‖v‖) • v) = μ * N := by
  have h0 := hv.ne
  rw [norm_eq_abs, abs_of_neg hv, smul_eq_mul]
  field_simp

/-- **On a compliant floor a slip motion starts at every state.** -/
theorem exists_compliantSlip {φ₀ : E} (hφ : φ₀ ∈ M.dom) (w₀ : E) {v₀ : ℝ} (hv : v₀ < 0)
    (g μ k y₀ z₀ : ℝ) : ∃ (T : ℝ) (φ w : ℝ → E) (v y z : ℝ → ℝ), 0 < T ∧
      M.CompliantSlip g μ k φ w v y z T ∧ φ 0 = φ₀ ∧ w 0 = w₀ ∧ v 0 = v₀ ∧ y 0 = y₀ ∧ z 0 = z₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let F : (((E × E) × ℝ) × (ℝ × ℝ)) × ℝ → ((E × E) × ℝ) × (ℝ × ℝ) := fun q ↦
    (M.drift q.1.1 - (k * q.2) • M.kick μ q.1.1,
      (q.1.2.2, M.slipCoeff μ q.1.1.1.1 q.1.1.2 * (k * q.2) + M.slipLoad g q.1.1.1.1 q.1.1.1.2))
  let x₀ : ((E × E) × ℝ) × (ℝ × ℝ) := (((φ₀, w₀), v₀), (y₀, z₀))
  have hF : ContDiffAt ℝ 1 F (x₀, max 0 (-y₀)) := by
    have h0 : ContDiffAt ℝ 1 (fun q : (((E × E) × ℝ) × (ℝ × ℝ)) × ℝ ↦ q.1.1) (x₀, max 0 (-y₀)) :=
      contDiffAt_fst.fst
    have h1 : ContDiffAt ℝ 1 (fun q : (((E × E) × ℝ) × (ℝ × ℝ)) × ℝ ↦ k * q.2)
        (x₀, max 0 (-y₀)) := contDiffAt_const.mul contDiffAt_snd
    have h2 := (contDiffAt_drift (M := M) (x := ((φ₀, w₀), v₀)) hφ).comp (x₀, max 0 (-y₀)) h0
    have h3 := (contDiffAt_kick (M := M) (x := ((φ₀, w₀), v₀)) μ hφ hv.ne).comp (x₀, max 0 (-y₀)) h0
    have h4 := (contDiffAt_slipCoeff_state (M := M) (x := ((φ₀, w₀), v₀)) μ hφ hv.ne).comp
      (x₀, max 0 (-y₀)) h0
    have h5 := (contDiffAt_slipLoad_state (M := M) (x := ((φ₀, w₀), v₀)) g hφ).comp
      (x₀, max 0 (-y₀)) h0
    exact (h2.sub (h1.smul h3)).prodMk (contDiffAt_fst.snd.snd.prodMk ((h4.mul h1).add h5))
  obtain ⟨K, s, hs, hK⟩ := hF.exists_lipschitzOnWith
  let j : ((E × E) × ℝ) × (ℝ × ℝ) → (((E × E) × ℝ) × (ℝ × ℝ)) × ℝ := fun x ↦ (x, max 0 (-x.2.1))
  have hj : LipschitzWith 1 j := by
    have h1 : LipschitzWith 1 fun x : ((E × E) × ℝ) × (ℝ × ℝ) ↦ max 0 (-x.2.1) := by
      have h2 : LipschitzWith 1 fun x : ((E × E) × ℝ) × (ℝ × ℝ) ↦ x.2.1 := by
        have h3 : LipschitzWith (1 * 1) (Prod.fst ∘ (Prod.snd : ((E × E) × ℝ) × (ℝ × ℝ) → ℝ × ℝ)) :=
          LipschitzWith.prod_fst.comp LipschitzWith.prod_snd
        rw [mul_one] at h3
        exact h3
      exact h2.neg.const_max 0
    simpa using LipschitzWith.id.prodMk h1
  have hs' : j ⁻¹' s ∈ 𝓝 x₀ := hj.continuous.continuousAt.preimage_mem_nhds hs
  have hl : LipschitzOnWith (K * 1) (F ∘ j) (j ⁻¹' s) :=
    hK.comp hj.lipschitzOnWith fun _ h ↦ h
  obtain ⟨x, ε, hε, hx0, hx⟩ := exists_solution_of_lipschitz hs' hl
  have hcont (t) (ht : t ∈ Ioo (-ε) ε) : ContinuousAt x t := (hx t ht).continuousAt
  have hc := hcont 0 ⟨by linarith, hε⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (x t).1.1.1 ∈ M.dom ∧ (x t).1.2 < 0 := by
    have h1 : ContinuousAt (fun t ↦ (x t).1.1.1) 0 := hc.fst.fst.fst
    have h2 : ContinuousAt (fun t ↦ (x t).1.2) 0 := hc.fst.snd
    refine (h1.eventually_mem (M.isOpen_dom.mem_nhds (by rw [hx0]; exact hφ))).and
      (h2.eventually_lt_const (by dsimp only; rw [hx0]; exact hv))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hin (t) (ht : t ∈ Ico 0 (min ε δ)) : (x t).1.1.1 ∈ M.dom ∧ (x t).1.2 < 0 := hball t (by
    rw [mem_ball_zero_iff, norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_le (min_le_right _ _))
  have hin' (t) (ht : t ∈ Ico 0 (min ε δ)) : t ∈ Ioo (-ε) ε :=
    ⟨by linarith [ht.1], ht.2.trans_le (min_le_left _ _)⟩
  refine ⟨min ε δ, fun t ↦ (x t).1.1.1, fun t ↦ (x t).1.1.2, fun t ↦ (x t).1.2, fun t ↦ (x t).2.1,
    fun t ↦ (x t).2.2, lt_min hε hδ, ⟨fun t ht ↦ (hcont t (hin' t ht)).continuousWithinAt,
      fun t ht ↦ (hin t ht).1, fun t ht ↦ (hin t ht).2, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩, by simp [hx0, x₀], by simp [hx0, x₀], by simp [hx0, x₀], by simp [hx0, x₀],
      by simp [hx0, x₀]⟩
  · have h1 := hx t (hin' t (Ioo_subset_Ico_self ht))
    refine (hasDerivAt_fst (hasDerivAt_fst (hasDerivAt_fst h1))).congr_deriv ?_
    simp [F, j, drift, kick]
  · exact hasDerivAt_fst (hasDerivAt_snd (hx t (hin' t (Ioo_subset_Ico_self ht))))
  · have h1 := hx t (hin' t (Ioo_subset_Ico_self ht))
    obtain ⟨hd, hv'⟩ := hin t (Ioo_subset_Ico_self ht)
    have hdyn := dynamics_slip hd g μ (x t).1.1.2 (x t).1.2 (k * max 0 (-(x t).2.1))
    rw [friction_of_neg hv'] at hdyn
    refine ⟨_, _, _, ?_, ?_, ?_, hdyn⟩
    · exact hasDerivAt_snd (hasDerivAt_fst (hasDerivAt_fst h1))
    · refine (hasDerivAt_snd (hasDerivAt_fst h1)).congr_deriv ?_
      simp only [F, j, Function.comp, drift, kick, Prod.snd_sub, Prod.smul_snd, map_sub, map_smul,
        smul_eq_mul]
      ring
    · exact hasDerivAt_snd (hasDerivAt_snd h1)

/-- **Impact without collision as the limit of a stiff floor.** The motion starts at a state with
`slipCoeff < 0` and `slipLoad < 0`, with `P` at height zero and without normal velocity. For every
`ε > 0`, on all sufficiently stiff floors the slip lasts less than the time `ε`. -/
theorem exists_stiffness {φ₀ w₀ : E} {v₀ : ℝ} (hφ : φ₀ ∈ M.dom) (hμ : 0 ≤ μ) (hv : v₀ < 0)
    (hp : M.slipCoeff μ φ₀ v₀ < 0) (hb : M.slipLoad g φ₀ w₀ < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ k ≥ k₀, ∀ (φ w : ℝ → E) (v y z : ℝ → ℝ) (T : ℝ), M.CompliantSlip g μ k φ w v y z T →
      φ 0 = φ₀ → w 0 = w₀ → v 0 = v₀ → y 0 = 0 → z 0 = 0 → T < ε := by
  have hm := M.mass_pos
  have h1ne : (-1 : ℝ) ≠ 0 := by norm_num
  -- the coefficients
  have cG : ContinuousOn (fun q ↦ M.response μ q (-1)) M.dom := fun q hq ↦
    (ContinuousAt.comp (g := fun x : E × ℝ ↦ M.response μ x.1 x.2) (f := fun q ↦ (q, (-1 : ℝ)))
      (contDiffAt_response (x := (q, (-1 : ℝ))) μ hq h1ne).continuousAt
      (by fun_prop)).continuousWithinAt
  have cp : ContinuousOn (fun q ↦ M.slipCoeff μ q (-1)) M.dom := fun q hq ↦
    (ContinuousAt.comp (g := fun x : E × ℝ ↦ M.slipCoeff μ x.1 x.2) (f := fun q ↦ (q, (-1 : ℝ)))
      (contDiffAt_slipCoeff (x := (q, (-1 : ℝ))) μ hq h1ne).continuousAt
      (by fun_prop)).continuousWithinAt
  have cX : ContinuousOn (fun q ↦ fderiv ℝ M.X q) M.dom := fun q hq ↦
    (contDiffAt_dX hq).continuousAt.continuousWithinAt
  have cY : ContinuousOn (fun q ↦ fderiv ℝ M.Y q) M.dom := fun q hq ↦
    (contDiffAt_dY hq).continuousAt.continuousWithinAt
  have cA : ContinuousOn (fun x : E × E ↦ M.solve x.1 (M.free x.1 x.2)) (M.dom ×ˢ univ) := fun x hx ↦
    (contDiffAt_solve (q := Prod.fst) hx.1 contDiffAt_fst
      (contDiffAt_free hx.1)).continuousAt.continuousWithinAt
  have cb : ContinuousOn (fun x : E × E ↦ M.slipLoad g x.1 x.2) (M.dom ×ˢ univ) := fun x hx ↦
    (contDiffAt_slipLoad g hx.1).continuousAt.continuousWithinAt
  have cD : ContinuousOn (fun x : E × E ↦ -fderiv ℝ M.X x.1 (M.solve x.1 (M.free x.1 x.2)) -
      fderiv ℝ (fderiv ℝ M.X) x.1 x.2 x.2) (M.dom ×ˢ univ) := fun x hx ↦
    (((((contDiffAt_dX hx.1).comp x contDiffAt_fst).clm_apply (contDiffAt_solve (q := Prod.fst) hx.1
      contDiffAt_fst (contDiffAt_free hx.1))).neg).sub
        (contDiffAt_second (M.smooth_X _ hx.1))).continuousAt.continuousWithinAt
  have hp' : M.slipCoeff μ φ₀ (-1) < 0 := by
    rw [slipCoeff_of_neg hφ hv] at hp; rwa [slipCoeff_of_neg hφ (by norm_num)]
  have hresp (q) : M.response μ q (-1) = M.solve q (fderiv ℝ M.Y q) +
      μ • M.solve q (fderiv ℝ M.X q) := by
    have h1 : fderiv ℝ M.Y q - (μ / ‖(-1 : ℝ)‖) • M.pull q (-1) =
        fderiv ℝ M.Y q + μ • fderiv ℝ M.X q := by
      ext e; simp [pull_apply]
    rw [response, h1, solve_add, solve_smul]
  have hc0 : 0 < μ / M.mass + fderiv ℝ M.X φ₀ (M.response μ φ₀ (-1)) := by
    have h1 : μ / M.mass + fderiv ℝ M.X φ₀ (M.response μ φ₀ (-1)) =
        μ * M.respT φ₀ + M.respTN φ₀ := by
      rw [hresp, map_add, map_smul, respT, respTN, smul_eq_mul]; ring
    rw [h1]
    have hD := resp_det hφ
    have hC := respN_pos hφ
    rw [slipCoeff_of_neg hφ hv] at hp
    have h2 : M.respTN φ₀ < 0 := by
      by_contra! h
      linarith [mul_nonneg hμ h]
    by_contra! h3
    have h4 := mul_nonneg (neg_nonneg.2 h2.le) (neg_nonneg.2 h3)
    have h5 := mul_pos_of_neg_of_neg hp h2
    nlinarith [respT_pos hφ, mul_nonneg hμ (respT_pos hφ).le]
  obtain ⟨k₀, key⟩ := stiff_stop M.isOpen_dom (A := fun x ↦ M.solve x.1 (M.free x.1 x.2))
    (G := fun q ↦ M.response μ q (-1))
    (D := fun x ↦ -fderiv ℝ M.X x.1 (M.solve x.1 (M.free x.1 x.2)) -
      fderiv ℝ (fderiv ℝ M.X) x.1 x.2 x.2) (b := fun x ↦ M.slipLoad g x.1 x.2)
    (c := fun q ↦ μ / M.mass + fderiv ℝ M.X q (M.response μ q (-1)))
    (p := fun q ↦ M.slipCoeff μ q (-1)) cA cD cb cG
    (continuousOn_const.add (cX.clm_apply cG)) cp hφ hp' hb hc0 v₀ hε
  refine ⟨k₀, fun k hk φ w v y z T h q0 w0 v0 y0 z0 ↦ ?_⟩
  by_contra! hT
  have hsub : Ico 0 ε ⊆ Ico 0 T := Ico_subset_Ico_right hT
  have hsub' : Ioo 0 ε ⊆ Ioo 0 T := Ioo_subset_Ioo_right hT
  have hc := h.continuousOn.mono hsub
  have cφ : ContinuousOn φ (Ico 0 ε) := hc.fst.fst.fst
  have cw : ContinuousOn w (Ico 0 ε) := hc.fst.fst.snd
  have cz : ContinuousOn z (Ico 0 ε) := hc.snd.snd
  have cYw : ContinuousOn (fun t ↦ fderiv ℝ M.Y (φ t) (w t)) (Ico 0 ε) :=
    (cY.comp cφ fun t ht ↦ h.mem_dom t (hsub ht)).clm_apply cw
  refine key k hk φ w v y z (fun t ↦ M.mass * (z t + fderiv ℝ M.Y (φ t) (w t) + g * t) -
    M.mass * fderiv ℝ M.Y φ₀ w₀) cφ cw hc.fst.snd hc.snd.fst cz ?_ q0 w0 v0 y0 z0 (by simp [q0, w0, z0])
    (fun t ht ↦ ?_) fun t ht ↦ (h.sliding t (hsub ht)).le
  · exact (continuousOn_const.mul ((cz.add cYw).add (by fun_prop))).sub continuousOn_const
  · have ht' := hsub' ht
    have hd := h.mem_dom t (Ioo_subset_Ico_self ht')
    have hvt := h.sliding t (Ioo_subset_Ico_self ht')
    obtain ⟨a, aₜ, aₙ, hw, hv', hz, hdyn⟩ := h.dynamics t ht'
    obtain ⟨e1, e2, e3⟩ := hdyn.eq_of_slip hd (friction_of_neg hvt μ _).symm
    have hG : M.response μ (φ t) (v t) = M.response μ (φ t) (-1) := by
      have h0 := hvt.ne
      have h1 : (μ / ‖v t‖) • M.pull (φ t) (v t) = (μ / ‖(-1 : ℝ)‖) • M.pull (φ t) (-1) := by
        ext e
        simp only [smul_apply, pull_apply, norm_eq_abs, abs_of_neg hvt]
        simp
        field_simp
      rw [response, response, h1]
    have hpt : M.slipCoeff μ (φ t) (v t) = M.slipCoeff μ (φ t) (-1) := by
      rw [slipCoeff, slipCoeff, hG]
    rw [hG] at e1
    rw [hpt] at e3
    refine ⟨h.shape t ht', e1 ▸ hw, hv'.congr_deriv ?_, h.height t ht', e3 ▸ hz, ?_⟩
    · have h0 := hvt.ne
      rw [e2, e1, norm_eq_abs, abs_of_neg hvt]
      simp only [map_sub, map_smul, smul_eq_mul]
      field_simp
      ring
    · have h1 : HasDerivAt (fun t ↦ fderiv ℝ M.Y (φ t)) (fderiv ℝ (fderiv ℝ M.Y) (φ t) (w t)) t :=
        ((contDiffAt_dY hd).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
          (h.shape t ht')
      refine ((((hz.fun_add (h1.clm_apply hw)).fun_add
        ((hasDerivAt_id' t).const_mul g)).const_mul M.mass).sub_const _).congr_deriv ?_
      have := hdyn.normal
      linarith

end SpatialMechanism

end LeanPainleve
