import LeanPainleve.SlipMotion
import LeanPainleve.DivergingLimit

/-!
# A diverging force needs a jam state

The converse of `JamState.exists_slipMotion`, up to equality in the inequalities. If the normal
force of a slip motion tends to infinity in finite time while the shape stays bounded, then the
motion converges to a state in which both coefficients of the force equation vanish, with the rates
of a jam state or their negatives. The velocities stay bounded because friction takes energy out of
the mechanism.

For one shape variable this turns the gap between jam states into a gap between motions.
-/

namespace LeanPainleve

open Real Set Filter Topology Metric

namespace Mechanism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kinetic energy (times two) and potential energy (times two) while `P` is on the floor and has
the velocity `v`. -/
noncomputable def energy (M : Mechanism E) (g : ℝ) (φ w : E) (v : ℝ) : ℝ :=
  M.mass * ((v + fderiv ℝ M.X φ w) ^ 2 + (fderiv ℝ M.Y φ w) ^ 2) + M.K φ w w +
    2 * (M.mass * g * M.Y φ)

variable {M : Mechanism E} {g μ : ℝ} {φ w : ℝ → E} {v N : ℝ → ℝ} {t₀ T t : ℝ}

/-- Vertical momentum: the normal force has an explicit primitive. -/
theorem SlipMotion.hasDerivAt_momentum (h : M.SlipMotion g μ φ w v N t₀ T) (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun t ↦ M.mass * (fderiv ℝ M.Y (φ t) (w t) + g * t)) (N t) t := by
  obtain ⟨a, aₜ, F, hw, -, hc⟩ := h.contact t ht
  have h1 : HasDerivAt (fun t ↦ fderiv ℝ M.Y (φ t)) (fderiv ℝ (fderiv ℝ M.Y) (φ t) (w t)) t :=
    (M.contDiff_fderiv_Y.differentiable (by norm_num) (φ t)).hasFDerivAt.comp_hasDerivAt t
      (h.shape t ht)
  refine (((h1.clm_apply hw).fun_add ((hasDerivAt_id t).const_mul g)).const_mul
    M.mass).congr_deriv ?_
  have := hc.normal
  linarith

/-- The energy changes by the power of the friction force. -/
theorem SlipMotion.hasDerivAt_energy (h : M.SlipMotion g μ φ w v N t₀ T) (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun t ↦ M.energy g (φ t) (w t) (v t)) (2 * (μ * N t * v t)) t := by
  obtain ⟨a, aₜ, F, hw, hv, hc⟩ := h.contact t ht
  have hφ := h.shape t ht
  have h1 : HasDerivAt (fun t ↦ fderiv ℝ M.Y (φ t)) (fderiv ℝ (fderiv ℝ M.Y) (φ t) (w t)) t :=
    (M.contDiff_fderiv_Y.differentiable (by norm_num) (φ t)).hasFDerivAt.comp_hasDerivAt t hφ
  have h2 : HasDerivAt (fun t ↦ fderiv ℝ M.X (φ t)) (fderiv ℝ (fderiv ℝ M.X) (φ t) (w t)) t :=
    (M.contDiff_fderiv_X.differentiable (by norm_num) (φ t)).hasFDerivAt.comp_hasDerivAt t hφ
  have h3 : HasDerivAt (fun t ↦ M.K (φ t)) (fderiv ℝ M.K (φ t) (w t)) t :=
    (M.smooth_K.differentiable (by norm_num) (φ t)).hasFDerivAt.comp_hasDerivAt t hφ
  have h4 : HasDerivAt (fun t ↦ M.Y (φ t)) (fderiv ℝ M.Y (φ t) (w t)) t :=
    (M.smooth_Y.differentiable (by norm_num) (φ t)).hasFDerivAt.comp_hasDerivAt t hφ
  refine (((((hv.fun_add (h2.clm_apply hw)).fun_pow 2).fun_add
    ((h1.clm_apply hw).fun_pow 2)).const_mul M.mass).fun_add
    ((h3.clm_apply hw).clm_apply hw) |>.fun_add
    ((h4.const_mul (M.mass * g)).const_mul 2)).congr_deriv ?_
  have e1 := hc.tangential
  have e2 := hc.normal
  have e3 := hc.shape (w t)
  have e4 := M.K_symm (φ t) (w t) a
  rw [hc.friction] at e1 e3
  simp only [add_apply]
  rw [e4]
  push_cast
  linear_combination 2 * (v t + fderiv ℝ M.X (φ t) (w t)) * e1 +
    2 * fderiv ℝ M.Y (φ t) (w t) * e2 + 2 * e3

variable [FiniteDimensional ℝ E]

/-- On a bounded set of shapes the inertia is bounded below. -/
theorem exists_K_lower_bound (M : Mechanism E) (R : ℝ) :
    ∃ k, 0 < k ∧ ∀ φ w, ‖φ‖ ≤ R → k * ‖w‖ ^ 2 ≤ M.K φ w w := by
  have hK := (isCompact_closedBall (0 : E) R).prod (isCompact_sphere (0 : E) 1)
  have hc : Continuous fun q : E × E ↦ M.K q.1 q.2 q.2 :=
    ((M.smooth_K.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨k, hk, hle⟩ := hK.exists_forall_le' hc.continuousOn (a := 0) fun q hq ↦
    M.K_pos q.1 q.2 fun h0 ↦ by simpa [h0] using hq.2
  refine ⟨k, hk, fun φ w hφ ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h1 := hle (φ, ‖w‖⁻¹ • w) ⟨by simpa using hφ, by simp [norm_smul, hn]⟩
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖w‖)
  have h3 : ‖w‖⁻¹ * (‖w‖⁻¹ * M.K φ w w) * ‖w‖ ^ 2 = M.K φ w w := by field_simp
  linarith

/-- During a slip motion with bounded shape the velocities stay bounded. -/
theorem SlipMotion.exists_bound (h : M.SlipMotion g μ φ w v N t₀ T) (hμ : 0 ≤ μ) {R : ℝ}
    (hR : ∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo t₀ T) :
    ∃ C, ∀ t ∈ Ioo t₁ T, ‖w t‖ ≤ C ∧ |v t| ≤ C := by
  obtain ⟨k, hk, hle⟩ := M.exists_K_lower_bound R
  have hc := isCompact_closedBall (0 : E) R
  obtain ⟨CY, hCY⟩ := hc.exists_bound_of_continuousOn M.smooth_Y.continuous.continuousOn
  obtain ⟨CX, hCX⟩ := hc.exists_bound_of_continuousOn M.contDiff_fderiv_X.continuous.continuousOn
  have hm := M.mass_pos
  have hanti : AntitoneOn (fun t ↦ M.energy g (φ t) (w t) (v t)) (Ioo t₀ T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun t ht ↦ (h.hasDerivAt_energy ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
      fun t ht ↦ ?_ <;> rw [interior_Ioo] at ht
    · exact (h.hasDerivAt_energy ht).differentiableAt.differentiableWithinAt
    · rw [(h.hasDerivAt_energy ht).deriv]
      obtain ⟨a, aₜ, F, -, -, hc⟩ := h.contact t ht
      have h1 := mul_nonneg hμ hc.normal_nonneg
      nlinarith [h.sliding t ht]
  obtain ⟨A, hA⟩ : ∃ A, A = M.energy g (φ t₁) (w t₁) (v t₁) + 2 * (M.mass * |g| * |CY|) :=
    ⟨_, rfl⟩
  have key (t) (ht : t ∈ Ioo t₁ T) :
      M.mass * (v t + fderiv ℝ M.X (φ t) (w t)) ^ 2 + M.K (φ t) (w t) (w t) ≤ A := by
    have ht' : t ∈ Ioo t₀ T := ⟨ht₁.1.trans ht.1, ht.2⟩
    have h1 := hanti ht₁ ht' ht.1.le
    simp only at h1
    rw [energy] at h1
    have h2 : |M.mass * g * M.Y (φ t)| ≤ M.mass * |g| * |CY| := by
      have h3 : |M.Y (φ t)| ≤ |CY| := (hCY _ (by simpa using hR t ht')).trans (le_abs_self _)
      rw [abs_mul, abs_mul, abs_of_pos hm]
      gcongr
    have h3 := neg_abs_le (M.mass * g * M.Y (φ t))
    have h4 := mul_nonneg hm.le (sq_nonneg (fderiv ℝ M.Y (φ t) (w t)))
    linarith
  refine ⟨√(A / k) + (√(A / M.mass) + |CX| * √(A / k)), fun t ht ↦ ?_⟩
  have ht' : t ∈ Ioo t₀ T := ⟨ht₁.1.trans ht.1, ht.2⟩
  have h1 := key t ht
  have h2 := hle (φ t) (w t) (hR t ht')
  have h3 := mul_nonneg hm.le (sq_nonneg (v t + fderiv ℝ M.X (φ t) (w t)))
  have h4 := mul_nonneg hk.le (sq_nonneg ‖w t‖)
  have h5 : ‖w t‖ ≤ √(A / k) := by
    refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hk]
    linarith
  have h6 : |v t + fderiv ℝ M.X (φ t) (w t)| ≤ √(A / M.mass) := by
    refine abs_le_sqrt ?_
    rw [le_div_iff₀ hm]
    linarith
  have h7 : |fderiv ℝ M.X (φ t) (w t)| ≤ |CX| * √(A / k) := by
    refine ((fderiv ℝ M.X (φ t)).le_opNorm (w t)).trans ?_
    gcongr
    exact (hCX _ (by simpa using hR t ht')).trans (le_abs_self _)
  have h8 : 0 ≤ |CX| * √(A / k) := by positivity
  refine ⟨by linarith [sqrt_nonneg (A / M.mass)], ?_⟩
  have h9 : |v t| ≤ |v t + fderiv ℝ M.X (φ t) (w t)| + |fderiv ℝ M.X (φ t) (w t)| := by
    simpa using abs_sub (v t + fderiv ℝ M.X (φ t) (w t)) (fderiv ℝ M.X (φ t) (w t))
  linarith [sqrt_nonneg (A / k)]

/-- The equations of motion in the form used in `limit_of_diverging`. -/
theorem SlipMotion.hasDerivAt_state (h : M.SlipMotion g μ φ w v N t₀ T) (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun t ↦ ((φ t, w t), v t))
      (M.drift ((φ t, w t), v t) - N t • M.kick μ ((φ t, w t), v t)) t := by
  obtain ⟨a, aₜ, F, hw, hv, hc⟩ := h.contact t ht
  refine (((h.shape t ht).prodMk hw).prodMk hv).congr_deriv ?_
  have ha := hc.shape_accel hc.friction
  have hm := M.mass_pos.ne'
  have hv' : aₜ = μ * N t / M.mass - fderiv ℝ M.X (φ t) a -
      fderiv ℝ (fderiv ℝ M.X) (φ t) (w t) (w t) := by
    have h1 := hc.tangential
    rw [hc.friction] at h1
    field_simp
    linarith
  rw [hv', ha]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [drift, kick]
  · simp only [drift, kick, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
    abel
  · simp only [drift, kick, Prod.snd_sub, Prod.smul_snd, map_neg, map_add, map_smul, smul_eq_mul]
    ring

/-- **A diverging force needs a jam state in the limit.** If the normal force of a slip motion with
bounded shape tends to infinity in finite time, the state converges, both coefficients of the force
equation vanish in the limit, and the rate of `slipLoad` lies between zero and the rate of
`slipCoeff`. -/
theorem SlipMotion.exists_limit (h : M.SlipMotion g μ φ w v N t₀ T) (hX : ContDiff ℝ 3 M.X)
    (hY : ContDiff ℝ 3 M.Y) (hK : ContDiff ℝ 2 M.K) (hμ : 0 ≤ μ) (hT : t₀ < T) {R : ℝ}
    (hR : ∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) (hN : Tendsto N (𝓝[<] T) atTop) :
    ∃ φ₁ w₁, Tendsto φ (𝓝[<] T) (𝓝 φ₁) ∧ Tendsto w (𝓝[<] T) (𝓝 w₁) ∧ M.slipCoeff μ φ₁ = 0 ∧
      M.slipLoad g φ₁ w₁ = 0 ∧ fderiv ℝ (M.slipLoad g φ₁) w₁ (M.response μ φ₁) ^ 2 ≤
        fderiv ℝ (M.slipCoeff μ) φ₁ w₁ * fderiv ℝ (M.slipLoad g φ₁) w₁ (M.response μ φ₁) := by
  obtain ⟨t₁, ht₁⟩ := nonempty_Ioo.2 hT
  have hsub {t} (ht : t ∈ Ioo t₁ T) : t ∈ Ioo t₀ T := ⟨ht₁.1.trans ht.1, ht.2⟩
  obtain ⟨C, hC⟩ := h.exists_bound hμ hR ht₁
  obtain ⟨CY, hCY⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    M.contDiff_fderiv_Y.continuous.continuousOn
  have hm := M.mass_pos
  obtain ⟨x₀, hx₀, h1, h2, h3⟩ := limit_of_diverging
    (P := fun x : (E × E) × ℝ ↦ M.slipCoeff μ x.1.1) (b := fun x ↦ M.slipLoad g x.1.1 x.1.2)
    ((M.contDiff_slipCoeff_vec μ).comp contDiff_fst.fst)
    ((M.contDiff_slipLoad g hY hK).comp contDiff_fst) (M.contDiff_drift hX hK).continuous
    (M.contDiff_kick μ).continuous (fun x ↦ by rw [fderiv_slipCoeff_state]; exact map_zero _) ht₁.2
    (fun t ht ↦ h.hasDerivAt_state (hsub ht)) (fun t ht ↦ by
      obtain ⟨a, aₜ, F, -, -, hc⟩ := h.contact t (hsub ht)
      exact (hc.normal_accel_eq hc.friction).symm)
    (fun t ht ↦ by
      obtain ⟨a, aₜ, F, -, -, hc⟩ := h.contact t (hsub ht)
      exact hc.normal_nonneg) hN (R := max (max R C) C) (fun t ht ↦ by
      rw [Prod.norm_mk, Prod.norm_mk, norm_eq_abs]
      exact max_le_max (max_le_max (hR t (hsub ht)) (hC t ht).1) (hC t ht).2)
    (fun t ht ↦ h.hasDerivAt_momentum (hsub ht))
    (M := M.mass * (|CY| * C + |g| * max |t₁| |T|)) (fun t ht ↦ by
      have h1 : fderiv ℝ M.Y (φ t) (w t) ≤ |CY| * C := by
        refine (le_abs_self _).trans (((fderiv ℝ M.Y (φ t)).le_opNorm (w t)).trans ?_)
        gcongr
        · exact (hCY _ (by simpa using hR t (hsub ht))).trans (le_abs_self _)
        · exact (hC t ht).1
      have h2 : g * t ≤ |g| * max |t₁| |T| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        gcongr
        exact abs_le_max_abs_abs ht.1.le ht.2.le
      gcongr)
  rw [fderiv_slipCoeff_state, M.fderiv_slipLoad_state hY hK] at h3
  exact ⟨x₀.1.1, x₀.1.2, (continuous_fst.fst.tendsto x₀).comp hx₀,
    (continuous_fst.snd.tendsto x₀).comp hx₀, h1, h2, h3⟩

end Mechanism

/-- **Gap for motions.** One shape variable: let the paradox first appear at `(μ₀, φ₀)` with
`β φ₀ ≠ 0`. For friction coefficients close to `μ₀`, the normal force of no slip motion with shapes
close to `φ₀` tends to infinity in finite time. -/
theorem Mechanism.exists_gap (M : Mechanism ℝ) {μ₀ φ₀ : ℝ} (hX : ContDiff ℝ 3 M.X)
    (hY : ContDiff ℝ 3 M.Y) (hK : ContDiff ℝ 2 M.K) (hμ₀ : 0 < μ₀) (h₀ : M.slipCoeff μ₀ φ₀ = 0)
    (hmin : ∀ᶠ φ in 𝓝 φ₀, 0 ≤ M.slipCoeff μ₀ φ) (hβ : M.β φ₀ ≠ 0) :
    ∃ ε > 0, ∀ μ ∈ ball μ₀ ε, ∀ g, 0 < g → ∀ (φ w v N : ℝ → ℝ) (t₀ T : ℝ), t₀ < T →
      M.SlipMotion g μ φ w v N t₀ T → (∀ t ∈ Ioo t₀ T, φ t ∈ ball φ₀ ε) →
      ¬ Tendsto N (𝓝[<] T) atTop := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (M.eventually_rate_lt h₀ hmin hβ)
  refine ⟨min (δ / 2) μ₀, by positivity, fun μ hμ g hg φ w v N t₀ T hT h hφ hN ↦ ?_⟩
  have hμ' : 0 ≤ μ := by
    have := (abs_lt.1 (mem_ball_iff_norm.1 hμ)).1
    linarith [min_le_right (δ / 2) μ₀]
  obtain ⟨φ₁, w₁, h1, -, h2, h3, h4⟩ := h.exists_limit hX hY hK hμ' hT (R := |φ₀| + δ) (fun t ht ↦ by
    have h5 := mem_ball_iff_norm.1 (hφ t ht)
    have h6 := norm_le_norm_add_norm_sub' (φ t) φ₀
    rw [norm_eq_abs φ₀] at h6
    linarith [min_le_left (δ / 2) μ₀]) hN
  have h5 : φ₁ ∈ closedBall φ₀ (δ / 2) := by
    refine isClosed_closedBall.mem_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact closedBall_subset_closedBall (min_le_left _ _) (ball_subset_closedBall (hφ t ht))
  have h6 : (μ, φ₁) ∈ ball (μ₀, φ₀) δ := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.1 hμ).trans_le ((min_le_left _ _).trans (by linarith)))
      ((mem_closedBall.1 h5).trans_lt (by linarith))
  exact (hball _ h6 g w₁ hg h3).not_ge h4

end LeanPainleve
