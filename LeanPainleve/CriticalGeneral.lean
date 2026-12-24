import LeanPainleve.CriticalShape
import LeanPainleve.TwoLinkArm

/-!
# The critical friction coefficient for any number of shape variables

The necessary condition of `SlipMotion.exists_limit` and the sufficient condition of
`JamState.exists_slipMotion` differ only in the case of equality. If some shape velocity `e`
satisfies the strict inequalities `rate of slipCoeff < rate of slipLoad < 0`, a small change of the
limit velocity in the direction `e` turns the weak condition into the strict one. So under this
condition on the shape the normal force diverges if and only if a jam state exists, and the critical
friction coefficient is the infimum of the coefficients with a jam state.

For the two-rod arm this critical value equals the smallest coefficient of the paradox. In
particular the ratio `2 / √3` of rigid bodies does not hold for all mechanisms.
-/

namespace LeanPainleve

open Real Set Filter Topology Metric

namespace Mechanism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Mechanism E} {g μ : ℝ} {φ w e : E}

omit [FiniteDimensional ℝ E] in
theorem loadDeriv_add_smul (φ w e v : E) (s : ℝ) :
    M.loadDeriv φ (w + s • e) v = M.loadDeriv φ w v + s * M.loadDeriv φ e v := by
  simp only [loadDeriv, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem loadDeriv_smul (φ w v : E) (s : ℝ) : M.loadDeriv φ (s • w) v = s * M.loadDeriv φ w v := by
  simp only [loadDeriv, map_smul, smul_apply, smul_eq_mul]
  ring

/-- **Jam states without gravity.** The value of `g` and the length of the velocity do not matter:
a jam state exists at a shape if and only if `slipCoeff` vanishes there and some velocity has
`slipLoad 0 > 0` and the right order of the rates. -/
theorem exists_jamState_iff_direction (hg : 0 < g) : (∃ w, M.JamState g μ φ w) ↔
    M.slipCoeff μ φ = 0 ∧ ∃ w, 0 < M.slipLoad 0 φ w ∧
      fderiv ℝ (M.slipCoeff μ) φ w < fderiv ℝ (M.slipLoad 0 φ) w (M.response μ φ) ∧
      fderiv ℝ (M.slipLoad 0 φ) w (M.response μ φ) < 0 := by
  constructor
  · rintro ⟨w, h⟩
    have h1 := h.load_eq
    have h2 := h.rate_lt
    have h3 := h.rate_neg
    rw [fderiv_slipLoad] at h2 h3
    rw [slipLoad_eq] at h1
    refine ⟨h.coeff_eq, w, ?_, ?_, ?_⟩
    · rw [slipLoad_eq]; linarith
    · rwa [fderiv_slipLoad]
    · rwa [fderiv_slipLoad]
  · rintro ⟨h0, w, h1, h2, h3⟩
    rw [fderiv_slipLoad] at h2 h3
    rw [slipLoad_eq, neg_zero, zero_add] at h1
    have hs : 0 < √(g / M.loadForm φ w w) := sqrt_pos.2 (div_pos hg h1)
    have hs2 : √(g / M.loadForm φ w w) ^ 2 * M.loadForm φ w w = g := by
      rw [sq_sqrt (div_pos hg h1).le, div_mul_cancel₀ _ h1.ne']
    generalize √(g / M.loadForm φ w w) = s at hs hs2
    refine ⟨s • w, h0, ?_, ?_, ?_⟩
    · rw [slipLoad_eq]
      simp only [map_smul, smul_apply, smul_eq_mul]
      linarith
    · rw [fderiv_slipLoad, loadDeriv_smul, map_smul, smul_eq_mul]
      exact mul_lt_mul_of_pos_left h2 hs
    · rw [fderiv_slipLoad, loadDeriv_smul]
      exact mul_neg_of_pos_of_neg hs h3

/-- **From the weak to the strict condition.** Let the state `(φ, w)` satisfy the necessary
condition for a diverging force. If some velocity `e` satisfies the strict inequalities for the
rates, there is a jam state at the same shape. -/
theorem exists_jamState_of_weak (hg : 0 < g) (h0 : M.slipCoeff μ φ = 0) (h1 : M.slipLoad g φ w = 0)
    (h2 : fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) ^ 2 ≤
      fderiv ℝ (M.slipCoeff μ) φ w * fderiv ℝ (M.slipLoad g φ) w (M.response μ φ))
    (he : fderiv ℝ (M.slipCoeff μ) φ e < fderiv ℝ (M.slipLoad g φ) e (M.response μ φ))
    (he' : fderiv ℝ (M.slipLoad g φ) e (M.response μ φ) < 0) : ∃ w, M.JamState g μ φ w := by
  rw [fderiv_slipLoad] at h2 he he'
  rw [slipLoad_eq] at h1
  -- a velocity `u = ± w` with `rate₁ ≤ rate₃ ≤ 0`
  obtain ⟨u, hu, hu1, hu2⟩ : ∃ u, 0 < M.loadForm φ u u ∧
      fderiv ℝ (M.slipCoeff μ) φ u ≤ M.loadDeriv φ u (M.response μ φ) ∧
      M.loadDeriv φ u (M.response μ φ) ≤ 0 := by
    have hw : 0 < M.loadForm φ w w := by linarith
    have hneg : M.loadDeriv φ (-w) (M.response μ φ) = -M.loadDeriv φ w (M.response μ φ) := by
      have := M.loadDeriv_smul φ w (M.response μ φ) (-1)
      simpa using this
    rcases lt_trichotomy (M.loadDeriv φ w (M.response μ φ)) 0 with h | h | h
    · exact ⟨w, hw, by nlinarith, h.le⟩
    · rcases le_total (fderiv ℝ (M.slipCoeff μ) φ w) 0 with h3 | h3
      · exact ⟨w, hw, by rw [h]; exact h3, h.le⟩
      · refine ⟨-w, by simpa using hw, ?_, ?_⟩
        · rw [hneg, h, map_neg]; linarith
        · rw [hneg, h, neg_zero]
    · refine ⟨-w, by simpa using hw, ?_, ?_⟩
      · rw [hneg, map_neg]; nlinarith
      · rw [hneg]; linarith
  -- move it in the direction `e`
  have hc : Continuous fun s : ℝ ↦ M.loadForm φ (u + s • e) (u + s • e) := by fun_prop
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < M.loadForm φ (u + s • e) (u + s • e) :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt (by simpa using hu)
  obtain ⟨s, hs, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  refine (exists_jamState_iff_direction hg).2 ⟨h0, u + s • e, ?_, ?_, ?_⟩
  · rw [slipLoad_eq, neg_zero, zero_add]; exact hs
  · rw [fderiv_slipLoad, loadDeriv_add_smul, map_add, map_smul, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left he hs0]
  · rw [fderiv_slipLoad, loadDeriv_add_smul]
    linarith [mul_neg_of_pos_of_neg hs0 he']

/-- A jam state gives a slip motion with bounded shape and a diverging force. -/
theorem JamState.exists_bounded_diverging (h : M.JamState g μ φ w) (hX : ContDiff ℝ 3 M.X)
    (hY : ContDiff ℝ 3 M.Y) (hK : ContDiff ℝ 2 M.K) :
    ∃ (φ' w' : ℝ → E) (v N : ℝ → ℝ) (t₀ T R : ℝ), t₀ < T ∧ M.SlipMotion g μ φ' w' v N t₀ T ∧
      (∀ t ∈ Ioo t₀ T, ‖φ' t‖ ≤ R) ∧ Tendsto N (𝓝[<] T) atTop := by
  have hU : {x : (E × E) × ℝ | x.1.1 ∈ ball φ 1} ∈ 𝓝 ((φ, w), (-1 : ℝ)) :=
    (continuous_fst.fst.tendsto ((φ, w), (-1 : ℝ))).eventually (ball_mem_nhds φ one_pos)
  obtain ⟨φ', w', v, N, T, hT, h1, h2, h3⟩ := h.exists_slipMotion hX hY hK (by norm_num) hU
  refine ⟨φ', w', v, N, 0, T, ‖φ‖ + 1, hT, h1, fun t ht ↦ ?_, h3⟩
  have h4 : ‖φ' t - φ‖ < 1 := mem_ball_iff_norm.1 (h2 t ht).1
  linarith [norm_le_norm_add_norm_sub' (φ' t) φ]

/-- **Characterization of jamming.** Suppose that at the shape of every state that satisfies the
necessary condition some velocity satisfies the strict inequalities for the rates. Then the normal
force of some slip motion with bounded shape diverges if and only if there is a jam state. -/
theorem exists_diverging_iff_jamState (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y)
    (hK : ContDiff ℝ 2 M.K) (hg : 0 < g) (hμ : 0 ≤ μ)
    (hrate : ∀ φ w, M.slipCoeff μ φ = 0 → M.slipLoad g φ w = 0 →
      fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) ^ 2 ≤
        fderiv ℝ (M.slipCoeff μ) φ w * fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) →
      ∃ e, fderiv ℝ (M.slipCoeff μ) φ e < fderiv ℝ (M.slipLoad g φ) e (M.response μ φ) ∧
        fderiv ℝ (M.slipLoad g φ) e (M.response μ φ) < 0) :
    (∃ (φ w : ℝ → E) (v N : ℝ → ℝ) (t₀ T R : ℝ), t₀ < T ∧ M.SlipMotion g μ φ w v N t₀ T ∧
      (∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) ∧ Tendsto N (𝓝[<] T) atTop) ↔ ∃ φ w, M.JamState g μ φ w := by
  constructor
  · rintro ⟨φ, w, v, N, t₀, T, R, hT, h, hR, hN⟩
    obtain ⟨φ₁, w₁, -, -, h1, h2, h3⟩ := h.exists_limit hX hY hK hμ hT hR hN
    obtain ⟨e, he, he'⟩ := hrate φ₁ w₁ h1 h2 h3
    exact ⟨φ₁, exists_jamState_of_weak hg h1 h2 h3 he he'⟩
  · rintro ⟨φ, w, h⟩
    exact h.exists_bounded_diverging hX hY hK

/-- **The critical friction coefficient for any number of shape variables.** Let `μC` be a lower
bound of the friction coefficients with a state that satisfies the necessary condition, and let jam
states exist for friction coefficients arbitrarily close to it. Then `μC` is the infimum of the
friction coefficients for which the normal force of a slip motion with bounded shape diverges. -/
theorem isGLB_diverging_of_jamState (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y)
    (hK : ContDiff ℝ 2 M.K) {μC : ℝ}
    (hC : ∀ μ φ w, 0 ≤ μ → M.slipCoeff μ φ = 0 → M.slipLoad g φ w = 0 →
      fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) ^ 2 ≤
        fderiv ℝ (M.slipCoeff μ) φ w * fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) → μC ≤ μ)
    (hC' : ∀ ε > 0, ∃ μ < μC + ε, 0 ≤ μ ∧ ∃ φ w, M.JamState g μ φ w) :
    IsGLB {μ | 0 ≤ μ ∧ ∃ (φ w : ℝ → E) (v N : ℝ → ℝ) (t₀ T R : ℝ), t₀ < T ∧
      M.SlipMotion g μ φ w v N t₀ T ∧ (∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) ∧ Tendsto N (𝓝[<] T) atTop}
      μC := by
  constructor
  · rintro μ ⟨hμ, φ, w, v, N, t₀, T, R, hT, h, hR, hN⟩
    obtain ⟨φ₁, w₁, -, -, h1, h2, h3⟩ := h.exists_limit hX hY hK hμ hT hR hN
    exact hC μ φ₁ w₁ hμ h1 h2 h3
  · intro c hc
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨μ, hlt, hμ, φ, w, h⟩ := hC' ε hε
    exact (hc ⟨hμ, h.exists_bounded_diverging hX hY hK⟩).trans_lt hlt

/-- **`μC` as the infimum over jam states.** Let `μC` be the infimum of the friction coefficients
with a jam state. If the condition on the rates holds at all states below `μC` that satisfy the
necessary condition, `μC` is also the infimum of the friction coefficients for which the normal force
of a slip motion with bounded shape diverges. -/
theorem isGLB_diverging_of_isGLB_jamState (hX : ContDiff ℝ 3 M.X) (hY : ContDiff ℝ 3 M.Y)
    (hK : ContDiff ℝ 2 M.K) (hg : 0 < g) {μC : ℝ}
    (hC : IsGLB {μ | 0 ≤ μ ∧ ∃ φ w, M.JamState g μ φ w} μC)
    (hrate : ∀ μ φ w, 0 ≤ μ → μ < μC → M.slipCoeff μ φ = 0 → M.slipLoad g φ w = 0 →
      fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) ^ 2 ≤
        fderiv ℝ (M.slipCoeff μ) φ w * fderiv ℝ (M.slipLoad g φ) w (M.response μ φ) →
      ∃ e, fderiv ℝ (M.slipCoeff μ) φ e < fderiv ℝ (M.slipLoad g φ) e (M.response μ φ) ∧
        fderiv ℝ (M.slipLoad g φ) e (M.response μ φ) < 0) :
    IsGLB {μ | 0 ≤ μ ∧ ∃ (φ w : ℝ → E) (v N : ℝ → ℝ) (t₀ T R : ℝ), t₀ < T ∧
      M.SlipMotion g μ φ w v N t₀ T ∧ (∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) ∧ Tendsto N (𝓝[<] T) atTop}
      μC := by
  refine isGLB_diverging_of_jamState (g := g) hX hY hK (fun μ φ w hμ h1 h2 h3 ↦ ?_) fun ε hε ↦ ?_
  · by_contra! hlt
    obtain ⟨e, he, he'⟩ := hrate μ φ w hμ hlt h1 h2 h3
    exact hlt.not_ge (hC.1 ⟨hμ, φ, exists_jamState_of_weak hg h1 h2 h3 he he'⟩)
  · obtain ⟨μ, ⟨hμ, h⟩, -, hlt⟩ := hC.exists_between (lt_add_of_pos_right μC hε)
    exact ⟨μ, hlt, hμ, h⟩

end Mechanism

/-! ### The arm: both critical values are equal -/

/-- The smallest friction coefficient with an inconsistent state of the arm is `8 / 15`. -/
theorem arm_isLeast_inconsistent {g : ℝ} (hg : 0 < g) :
    IsLeast {μ | 0 ≤ μ ∧ ∃ φ w, ¬ ∃ a aₜ aₙ N F, arm.SlipContact g μ φ w a aₜ aₙ N F} (8 / 15) := by
  refine ⟨⟨by norm_num, (armAngle, armAngle), 0, ?_⟩, ?_⟩
  · rw [Mechanism.exists_slipContact_iff]
    have h : arm.slipCoeff (8 / 15) (armAngle, armAngle) = 0 := by simpa using arm_slipCoeff_add 0 0
    rw [h, Mechanism.slipLoad_eq]
    simp [hg]
  · rintro μ ⟨h0, φ, w, h⟩
    by_contra! hlt
    exact h (arm_consistent h0 hlt g φ w)

/-- The critical friction coefficient for a diverging force of the arm is `8 / 15`, too. -/
theorem arm_isGLB_diverging {g : ℝ} (hg : 0 < g) :
    IsGLB {μ | 0 ≤ μ ∧ ∃ (φ w : ℝ → ℝ × ℝ) (v N : ℝ → ℝ) (t₀ T R : ℝ), t₀ < T ∧
      arm.SlipMotion g μ φ w v N t₀ T ∧ (∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) ∧
      Tendsto N (𝓝[<] T) atTop} (8 / 15) := by
  constructor
  · rintro μ ⟨h0, φ, w, v, N, t₀, T, R, hT, h, hR, hN⟩
    by_contra! hlt
    exact arm_not_diverging h0 hlt hT h hR hN
  · intro c hc
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨μ, hμ, h⟩ := arm_no_gap hε
    obtain ⟨φ, w, v, N, T, hT, h1, h2, h3⟩ := h g hg
    refine (hc ⟨by linarith [hμ.1], φ, w, v, N, 0, T, ‖(armAngle, armAngle)‖ + ε, hT, h1,
      fun t ht ↦ ?_, h3⟩).trans_lt hμ.2
    have h4 := mem_ball_iff_norm.1 (h2 t ht)
    linarith [norm_le_norm_add_norm_sub' (φ t) (armAngle, armAngle)]

/-- **The ratio `2 / √3` is not universal.** For rigid bodies the critical friction coefficient for a
diverging force is `2 / √3` times the smallest coefficient `μ₀` of the paradox. For the arm the two
values are equal. -/
theorem arm_ratio {g μ₀ μC : ℝ} (hg : 0 < g)
    (h₀ : IsLeast {μ | 0 ≤ μ ∧ ∃ φ w, ¬ ∃ a aₜ aₙ N F, arm.SlipContact g μ φ w a aₜ aₙ N F} μ₀)
    (hC : IsGLB {μ | 0 ≤ μ ∧ ∃ (φ w : ℝ → ℝ × ℝ) (v N : ℝ → ℝ) (t₀ T R : ℝ), t₀ < T ∧
      arm.SlipMotion g μ φ w v N t₀ T ∧ (∀ t ∈ Ioo t₀ T, ‖φ t‖ ≤ R) ∧
      Tendsto N (𝓝[<] T) atTop} μC) : μC = μ₀ ∧ μC < 2 / √3 * μ₀ := by
  obtain rfl := h₀.unique (arm_isLeast_inconsistent hg)
  obtain rfl := hC.unique (arm_isGLB_diverging hg)
  have h3 : √3 < 2 := by rw [sqrt_lt' two_pos]; norm_num
  have h4 : 1 < 2 / √3 := by rwa [one_lt_div (by positivity)]
  exact ⟨rfl, by nlinarith⟩

end LeanPainleve
