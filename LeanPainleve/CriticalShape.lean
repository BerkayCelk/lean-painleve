import LeanPainleve.LimitState

/-!
# The critical friction coefficient for one shape variable

For a mechanism with one shape variable, whether the normal force of a slip motion can diverge is
decided by the shape alone: at a shape where `slipCoeff` vanishes, compare `2 * β` with `jamRate`.
The strict inequality is sufficient and the weak one is necessary, so the infimum of the friction
coefficients with a diverging force can be read off from the functions `X`, `Y`, `K`.
-/

namespace LeanPainleve

open Real Set Filter Topology Metric

namespace Mechanism

variable (M : Mechanism ℝ) {g μ μ₀ φ : ℝ}

/-- Rate of `slipCoeff` along the shape variable, scaled so that it can be compared with `2 * β`. -/
noncomputable def jamRate (μ φ : ℝ) : ℝ :=
  -(M.mass * fderiv ℝ M.Y φ 1 * fderiv ℝ (M.slipCoeff μ) φ 1)

/-- The friction coefficient at which the paradox starts in the shape `φ`. -/
noncomputable def critCoeff (φ : ℝ) : ℝ :=
  -(M.k φ + M.mass * fderiv ℝ M.Y φ 1 ^ 2) / (M.mass * (fderiv ℝ M.X φ 1 * fderiv ℝ M.Y φ 1))

variable {M}

theorem response_of_coeff_eq (h : M.slipCoeff μ φ = 0) :
    M.mass * fderiv ℝ M.Y φ 1 * M.response μ φ = -1 := by
  have hm := M.mass_pos.ne'
  rw [slipCoeff, apply_real] at h
  field_simp at h
  linarith

/-- Product of the two rates in a state where both coefficients of the force equation vanish. -/
theorem rates_of_coeff_eq (h : M.slipCoeff μ φ = 0) (w : ℝ) :
    fderiv ℝ (M.slipCoeff μ) φ w = M.jamRate μ φ * (w * M.response μ φ) := by
  rw [apply_real, jamRate]
  linear_combination (w * fderiv ℝ (M.slipCoeff μ) φ 1) * response_of_coeff_eq h

/-- **Jam states in terms of the shape.** -/
theorem exists_jamState_iff (hg : 0 < g) : (∃ w, M.JamState g μ φ w) ↔
    M.slipCoeff μ φ = 0 ∧ 0 < M.β φ ∧ 2 * M.β φ < M.jamRate μ φ := by
  constructor
  · rintro ⟨w, h⟩
    have h1 := h.load_eq
    have h2 := h.rate_lt
    have h3 := h.rate_neg
    rw [slipLoad_real] at h1
    rw [rates_of_coeff_eq h.coeff_eq] at h2
    rw [fderiv_slipLoad_real] at h2 h3
    have hβ : 0 < M.β φ := by
      by_contra! hc
      nlinarith [mul_nonneg (neg_nonneg.2 hc) (sq_nonneg w)]
    refine ⟨h.coeff_eq, hβ, ?_⟩
    have h4 : w * M.response μ φ < 0 := by
      by_contra! hc
      nlinarith [mul_nonneg hβ.le hc]
    by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (neg_nonneg.2 h4.le)]
  · rintro ⟨h0, hβ, hlt⟩
    have hG : M.response μ φ ≠ 0 := by
      intro h
      have := response_of_coeff_eq h0
      rw [h] at this
      norm_num at this
    obtain ⟨w, hw, hs⟩ : ∃ w : ℝ, w ^ 2 = g / M.β φ ∧ w * M.response μ φ < 0 := by
      have hq := div_pos hg hβ
      rcases hG.lt_or_gt with h | h
      · exact ⟨√(g / M.β φ), sq_sqrt hq.le, mul_neg_of_pos_of_neg (sqrt_pos.2 hq) h⟩
      · exact ⟨-√(g / M.β φ), by rw [neg_sq, sq_sqrt hq.le],
          mul_neg_of_neg_of_pos (neg_neg_of_pos (sqrt_pos.2 hq)) h⟩
    refine ⟨w, h0, ?_, ?_, ?_⟩
    · rw [slipLoad_real, hw]
      field_simp
      ring
    · rw [rates_of_coeff_eq h0, fderiv_slipLoad_real]
      nlinarith
    · rw [fderiv_slipLoad_real]
      nlinarith

/-- The necessary condition at the limit of a motion with a diverging force. -/
theorem le_jamRate (hg : 0 < g) {w : ℝ} (h0 : M.slipCoeff μ φ = 0) (h1 : M.slipLoad g φ w = 0)
    (h2 : fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) ^ 2 ≤
      fderiv ℝ (M.slipCoeff μ) φ w * fderiv ℝ (M.slipLoad g φ) w (M.response μ φ)) :
    0 < M.β φ ∧ 2 * M.β φ ≤ M.jamRate μ φ := by
  rw [slipLoad_real] at h1
  rw [rates_of_coeff_eq h0, fderiv_slipLoad_real] at h2
  have hβ : 0 < M.β φ := by
    by_contra! hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) (sq_nonneg w)]
  refine ⟨hβ, ?_⟩
  have hw : w ≠ 0 := by
    rintro rfl
    simp [hg.ne'] at h1
  have hG : M.response μ φ ≠ 0 := by
    intro h
    have := response_of_coeff_eq h0
    rw [h] at this
    norm_num at this
  have h3 : 0 < M.β φ * (w * M.response μ φ) ^ 2 := by positivity
  by_contra! hc
  nlinarith [mul_pos (sub_pos.2 hc) h3]

/-- `slipCoeff` vanishes exactly at the friction coefficient `critCoeff`. -/
theorem slipCoeff_eq_mul (h : fderiv ℝ M.X φ 1 * fderiv ℝ M.Y φ 1 ≠ 0) (μ : ℝ) :
    M.slipCoeff μ φ =
      (μ - M.critCoeff φ) * (fderiv ℝ M.X φ 1 * fderiv ℝ M.Y φ 1 / M.k φ) := by
  have hm := M.mass_pos.ne'
  have hk := (M.k_pos φ).ne'
  have hX := left_ne_zero_of_mul h
  have hY := right_ne_zero_of_mul h
  rw [slipCoeff_real, critCoeff]
  field_simp
  ring

theorem slipCoeff_eq_zero_iff : M.slipCoeff μ φ = 0 ↔
    fderiv ℝ M.X φ 1 * fderiv ℝ M.Y φ 1 ≠ 0 ∧ μ = M.critCoeff φ := by
  have hk := M.k_pos φ
  constructor
  · intro h
    have hne : fderiv ℝ M.X φ 1 * fderiv ℝ M.Y φ 1 ≠ 0 := by
      intro h0
      rw [slipCoeff_real] at h
      have h1 : fderiv ℝ M.Y φ 1 * (fderiv ℝ M.Y φ 1 + μ * fderiv ℝ M.X φ 1) =
          fderiv ℝ M.Y φ 1 ^ 2 := by linear_combination μ * h0
      rw [h1] at h
      have h2 := one_div_pos.2 M.mass_pos
      have h3 : 0 ≤ fderiv ℝ M.Y φ 1 ^ 2 / M.k φ := by positivity
      linarith
    rw [slipCoeff_eq_mul hne] at h
    refine ⟨hne, ?_⟩
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h (div_ne_zero hne hk.ne')
  · rintro ⟨hne, rfl⟩
    rw [slipCoeff_eq_mul hne, sub_self, zero_mul]

theorem differentiableAt_critCoeff (h : fderiv ℝ M.X φ 1 * fderiv ℝ M.Y φ 1 ≠ 0) :
    DifferentiableAt ℝ M.critCoeff φ := by
  have hX := M.contDiff_dX.differentiable (by norm_num) φ
  have hY := M.contDiff_dY.differentiable (by norm_num) φ
  have hk := M.contDiff_k.differentiable (by norm_num) φ
  exact ((hk.fun_add ((hY.fun_pow 2).const_mul _)).fun_neg).fun_div ((hX.fun_mul hY).const_mul _)
    (mul_ne_zero M.mass_pos.ne' h)

/-- `jamRate` in terms of the slope of `critCoeff`. -/
theorem jamRate_critCoeff (h : fderiv ℝ M.X φ 1 * fderiv ℝ M.Y φ 1 ≠ 0) :
    M.jamRate (M.critCoeff φ) φ =
      M.mass * fderiv ℝ M.X φ 1 * fderiv ℝ M.Y φ 1 ^ 2 * deriv M.critCoeff φ / M.k φ := by
  have hX := M.contDiff_dX.differentiable (by norm_num) φ
  have hY := M.contDiff_dY.differentiable (by norm_num) φ
  have hk := M.contDiff_k.differentiable (by norm_num) φ
  have h1 := ((differentiableAt_critCoeff h).hasDerivAt.const_sub (M.critCoeff φ)).fun_mul
    ((hX.fun_mul hY).fun_div hk (M.k_pos φ).ne').hasDerivAt
  have h2 : HasDerivAt (M.slipCoeff (M.critCoeff φ))
      (-deriv M.critCoeff φ * (fderiv ℝ M.X φ 1 * fderiv ℝ M.Y φ 1 / M.k φ)) φ := by
    refine (h1.congr_deriv (by rw [sub_self, zero_mul, add_zero])).congr_of_eventuallyEq ?_
    have hc : Continuous fun ψ ↦ fderiv ℝ M.X ψ 1 * fderiv ℝ M.Y ψ 1 :=
      M.contDiff_dX.continuous.mul M.contDiff_dY.continuous
    filter_upwards [(hc.tendsto φ).eventually_ne h] with ψ hψ
    exact slipCoeff_eq_mul hψ _
  have h3 : fderiv ℝ (M.slipCoeff (M.critCoeff φ)) φ 1 = _ := h2.deriv
  rw [jamRate, h3]
  ring

/-- **Sufficient condition.** -/
theorem exists_diverging_of_lt_jamRate (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y)
    (hK : ContDiff ℝ 2 M.K) (hg : 0 < g) (h0 : M.slipCoeff μ φ = 0) (hβ : 0 < M.β φ)
    (hlt : 2 * M.β φ < M.jamRate μ φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ' w v N : ℝ → ℝ) (T : ℝ), 0 < T ∧ M.SlipMotion g μ φ' w v N 0 T ∧
      (∀ t ∈ Ioo 0 T, φ' t ∈ ball φ ε) ∧ Tendsto N (𝓝[<] T) atTop := by
  obtain ⟨w, hw⟩ := (exists_jamState_iff hg).2 ⟨h0, hβ, hlt⟩
  have hU : {x : (ℝ × ℝ) × ℝ | x.1.1 ∈ ball φ ε} ∈ 𝓝 ((φ, w), (-1 : ℝ)) :=
    (continuous_fst.fst.tendsto ((φ, w), (-1 : ℝ))).eventually (ball_mem_nhds φ hε)
  obtain ⟨φ', w', v', N, T, hT, h1, h2, h3⟩ := hw.exists_slipMotion hX hY hK (by norm_num) hU
  exact ⟨φ', w', v', N, T, hT, h1, fun t ht ↦ (h2 t ht).1, h3⟩

/-- **Necessary condition.** The shape converges to one that satisfies the weak inequality. -/
theorem SlipMotion.exists_le_jamRate {φ w v N : ℝ → ℝ} {t₀ T R : ℝ}
    (h : M.SlipMotion g μ φ w v N t₀ T) (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y)
    (hK : ContDiff ℝ 2 M.K) (hg : 0 < g) (hμ : 0 ≤ μ) (hT : t₀ < T)
    (hR : ∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) (hN : Tendsto N (𝓝[<] T) atTop) :
    ∃ φ₁, Tendsto φ (𝓝[<] T) (𝓝 φ₁) ∧ M.slipCoeff μ φ₁ = 0 ∧ 0 < M.β φ₁ ∧
      2 * M.β φ₁ ≤ M.jamRate μ φ₁ := by
  obtain ⟨φ₁, w₁, h1, -, h2, h3, h4⟩ := h.exists_limit hX hY hK hμ hT hR hN
  exact ⟨φ₁, h1, h2, le_jamRate hg h2 h3 h4⟩

/-- **The critical friction coefficient.** Let `μC` be the infimum of the friction coefficients for
which some shape satisfies the weak inequality, and suppose that the strict inequality holds for
friction coefficients arbitrarily close to it. Then `μC` is the infimum of the friction coefficients
for which the normal force of a slip motion with bounded shape diverges, whatever the value of `g`. -/
theorem isGLB_diverging (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y) (hK : ContDiff ℝ 2 M.K)
    (hg : 0 < g) {μC : ℝ}
    (hC : ∀ μ φ, 0 ≤ μ → M.slipCoeff μ φ = 0 → 0 < M.β φ → 2 * M.β φ ≤ M.jamRate μ φ → μC ≤ μ)
    (hC' : ∀ ε > 0, ∃ μ < μC + ε, 0 ≤ μ ∧ ∃ φ, M.slipCoeff μ φ = 0 ∧ 0 < M.β φ ∧
      2 * M.β φ < M.jamRate μ φ) :
    IsGLB {μ | 0 ≤ μ ∧ ∃ (φ w v N : ℝ → ℝ) (t₀ T R : ℝ), t₀ < T ∧ M.SlipMotion g μ φ w v N t₀ T ∧
      (∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) ∧ Tendsto N (𝓝[<] T) atTop} μC := by
  constructor
  · rintro μ ⟨hμ, φ, w, v, N, t₀, T, R, hT, h, hR, hN⟩
    obtain ⟨φ₁, -, h1, h2, h3⟩ := h.exists_le_jamRate hX hY hK hg hμ hT hR hN
    exact hC μ φ₁ hμ h1 h2 h3
  · intro c hc
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨μ, hlt, hμ, φ, h1, h2, h3⟩ := hC' ε hε
    obtain ⟨φ', w, v, N, T, hT, h4, h5, h6⟩ :=
      exists_diverging_of_lt_jamRate hX hY hK hg h1 h2 h3 one_pos
    refine (hc ⟨hμ, φ', w, v, N, 0, T, ‖φ‖ + 1, hT, h4, fun t ht ↦ ?_, h6⟩).trans_lt hlt
    have h7 := mem_ball_iff_norm.1 (h5 t ht)
    linarith [norm_le_norm_add_norm_sub' (φ' t) φ]

/-- **Gap on a compact set of shapes.** Let `μ₀` be a friction coefficient at which the paradox does
not appear yet, `slipCoeff μ₀ ≥ 0` close to `S`, and let `β` be nonzero where `slipCoeff μ₀`
vanishes. Then for friction coefficients up to some value above `μ₀`, the normal force of no slip
motion with shapes in `S` diverges. -/
theorem exists_gap_of_isCompact {S : Set ℝ} (hS : IsCompact S) (hX : ContDiff ℝ 3 M.X)
    (hY : ContDiff ℝ 3 M.Y) (hK : ContDiff ℝ 2 M.K) (hμ₀ : 0 < μ₀)
    (hmin : ∀ φ ∈ S, ∀ᶠ ψ in 𝓝 φ, 0 ≤ M.slipCoeff μ₀ ψ)
    (hβ : ∀ φ ∈ S, M.slipCoeff μ₀ φ = 0 → M.β φ ≠ 0) :
    ∃ ε > 0, ∀ μ ∈ ball μ₀ ε, ∀ g, 0 < g → ∀ (φ w v N : ℝ → ℝ) (t₀ T : ℝ), t₀ < T →
      M.SlipMotion g μ φ w v N t₀ T → (∀ t ∈ Ioo t₀ T, φ t ∈ S) →
      ¬ Tendsto N (𝓝[<] T) atTop := by
  have key := hS.eventually_forall_of_forall_eventually (x₀ := μ₀)
    (P := fun μ φ ↦ ∀ g w, 0 < g → M.slipCoeff μ φ = 0 → M.slipLoad g φ w = 0 →
      fderiv ℝ (M.slipCoeff μ) φ w * fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) <
        fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) ^ 2) fun φ hφ ↦ by
    by_cases h0 : M.slipCoeff μ₀ φ = 0
    · filter_upwards [M.eventually_rate_lt h0 (hmin φ hφ) (hβ φ hφ h0)] with q hq g w hg _ h
      exact hq g w hg h
    · filter_upwards [(M.contDiff_slipCoeff.continuous.tendsto (μ₀, φ)).eventually_ne h0] with
        q hq g w _ h
      exact absurd h hq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 key
  refine ⟨min δ μ₀, by positivity, fun μ hμ g hg φ w v N t₀ T hT h hφ hN ↦ ?_⟩
  have hμ' : 0 ≤ μ := by
    have := (abs_lt.1 (mem_ball_iff_norm.1 hμ)).1
    linarith [min_le_right δ μ₀]
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  obtain ⟨φ₁, w₁, h1, -, h2, h3, h4⟩ :=
    h.exists_limit hX hY hK hμ' hT (fun t ht ↦ hR _ (hφ t ht)) hN
  have h5 : φ₁ ∈ S := hS.isClosed.mem_of_tendsto h1 (by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using hφ t ht)
  exact (hball μ (ball_subset_ball (min_le_left _ _) hμ) φ₁ h5 g w₁ hg h2 h3).not_ge h4

end Mechanism

/-! ### Check: the rigid body -/

section RigidBody

variable {m r l μ θ : ℝ} (hm : 0 < m) (hr : 0 < r)

theorem rigidBody_dX (θ : ℝ) : fderiv ℝ (rigidBody m r l hm hr).X θ 1 = -(l * sin θ) := by
  have : HasDerivAt (rigidBody m r l hm hr).X (l * -sin θ) θ := (hasDerivAt_cos θ).const_mul l
  rw [this.hasFDerivAt.fderiv]
  simp

theorem rigidBody_dY (θ : ℝ) : fderiv ℝ (rigidBody m r l hm hr).Y θ 1 = l * cos θ := by
  have : HasDerivAt (rigidBody m r l hm hr).Y (l * cos θ) θ := (hasDerivAt_sin θ).const_mul l
  rw [this.hasFDerivAt.fderiv]
  simp

theorem rigidBody_β (θ : ℝ) : (rigidBody m r l hm hr).β θ = l * sin θ := by
  have h1 : fderiv ℝ (rigidBody m r l hm hr).K θ = 0 :=
    (hasFDerivAt_const ((m * r ^ 2) • ContinuousLinearMap.mul ℝ ℝ) θ).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (rigidBody m r l hm hr).Y) θ 1 1 = -(l * sin θ) := by
    have hd := (((rigidBody m r l hm hr).contDiff_fderiv_Y.differentiable (by norm_num)
      θ).hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℝ) θ)).hasDerivAt
    have h3 : HasDerivAt (fun θ ↦ fderiv ℝ (rigidBody m r l hm hr).Y θ 1) (l * -sin θ) θ := by
      rw [funext (rigidBody_dY hm hr)]
      exact (hasDerivAt_cos θ).const_mul l
    have := hd.unique h3
    simpa using this
  rw [Mechanism.β, h1, h2]
  simp

/-- For the rigid body the inequality is the one behind `μCrit`: it holds exactly where
`3 r² tan² θ < r² + l²`. -/
theorem rigidBody_jamRate_iff (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (h : (rigidBody m r l hm hr).slipCoeff μ θ = 0) :
    2 * (rigidBody m r l hm hr).β θ < (rigidBody m r l hm hr).jamRate μ θ ↔
      3 * (r ^ 2 * tan θ ^ 2) < r ^ 2 + l ^ 2 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩
  have hk (θ) : (rigidBody m r l hm hr).k θ = m * r ^ 2 := by
    change ((m * r ^ 2) • ContinuousLinearMap.mul ℝ ℝ) 1 1 = _
    simp
  have hp (θ) : (rigidBody m r l hm hr).slipCoeff μ θ =
      1 / m + l ^ 2 / (m * r ^ 2) * (cos θ * (cos θ - μ * sin θ)) := by
    rw [Mechanism.slipCoeff_real, rigidBody_dX, rigidBody_dY, hk]
    change 1 / m + _ = _
    ring
  have hd : fderiv ℝ ((rigidBody m r l hm hr).slipCoeff μ) θ 1 = l ^ 2 / (m * r ^ 2) *
      (-sin θ * (cos θ - μ * sin θ) + cos θ * (-sin θ - μ * cos θ)) := by
    have h1 := (((hasDerivAt_cos θ).fun_mul ((hasDerivAt_cos θ).fun_sub
      ((hasDerivAt_sin θ).const_mul μ))).const_mul (l ^ 2 / (m * r ^ 2))).const_add (1 / m)
    rw [← funext hp] at h1
    exact h1.deriv
  have h2 := sin_sq_add_cos_sq θ
  have h3 : r ^ 2 + l ^ 2 * (cos θ * (cos θ - μ * sin θ)) = 0 := by
    rw [hp] at h
    field_simp at h
    linarith
  have key : (rigidBody m r l hm hr).jamRate μ θ - 2 * (rigidBody m r l hm hr).β θ =
      l / (r ^ 2 * sin θ) * ((r ^ 2 + l ^ 2) * cos θ ^ 2 - 3 * (r ^ 2 * sin θ ^ 2)) := by
    rw [Mechanism.jamRate, rigidBody_β, rigidBody_dY, hd]
    change -(m * _ * _) - _ = _
    field_simp
    linear_combination (sin θ ^ 2 - cos θ ^ 2) * h3 + l ^ 2 * cos θ ^ 2 * h2
  have h4 : 0 < l / (r ^ 2 * sin θ) := by positivity
  rw [← sub_pos, key, mul_pos_iff_of_pos_left h4, sub_pos, tan_eq_sin_div_cos, div_pow,
    ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]

end RigidBody

end LeanPainleve
