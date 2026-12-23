import LeanPainleve.Defs
import LeanPainleve.Threshold

/-!
# The Painlevé paradox

If `l * sin θ * ω ^ 2 < g` (gravity presses the contact end onto the floor), the sliding rod has a
consistent solution exactly when `μ < μP θ`.
-/

namespace LeanPainleve

open Real

variable {m l g μ θ ω a aₙ α N F : ℝ}

/-- Coefficient of the normal force in the normal acceleration of the contact end, times `m`. -/
noncomputable def contactCoeff (μ θ : ℝ) : ℝ := 1 + 3 * cos θ ^ 2 - 3 * μ * sin θ * cos θ

/-- Eliminating `α` and `F`: the normal acceleration is an affine function of `N`. -/
theorem SlidingDynamics.normal_accel_eq (hl : 0 < l)
    (h : SlidingDynamics m l g μ θ ω a aₙ α N F) :
    m * aₙ = N * contactCoeff μ θ - m * (g - l * sin θ * ω ^ 2) := by
  obtain ⟨-, hy, he, rfl⟩ := h
  have hα : m * l * α = 3 * (μ * N * sin θ - N * cos θ) := by
    apply mul_left_cancel₀ hl.ne'
    linear_combination 3 * he
  unfold contactCoeff
  linear_combination hy - cos θ * hα

theorem contactCoeff_nonpos_iff (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    contactCoeff μ θ ≤ 0 ↔ μP θ ≤ μ := by
  rw [contactCoeff, μP, div_le_iff₀ (mul_pos (sin_pos_of_acute h₀ h₁) (cos_pos_of_acute h₀ h₁))]
  constructor <;> intro h <;> linarith

theorem contactCoeff_pos_iff (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    0 < contactCoeff μ θ ↔ μ < μP θ := by
  rw [← not_le, contactCoeff_nonpos_iff h₀ h₁, not_le]

/-- **Painlevé paradox**, including the critical value: no consistent solution if `μP θ ≤ μ`. -/
theorem no_solution_of_μP_le (hm : 0 < m) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) (hμ : μP θ ≤ μ) : ¬ HasConsistentSolution m l g μ θ ω := by
  rintro ⟨a, aₙ, α, N, F, h⟩
  have hB := (contactCoeff_nonpos_iff h₀ h₁).2 hμ
  have hN := mul_nonpos_of_nonneg_of_nonpos h.normal_nonneg hB
  have ha := mul_nonneg hm.le h.accel_nonneg
  linarith [h.normal_accel_eq hl, mul_pos hm (sub_pos.2 hg)]

/-- **Painlevé paradox**: no consistent solution if `μ > μP θ`. -/
theorem painleve_paradox (hm : 0 < m) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) (hμ : μP θ < μ) : ¬ HasConsistentSolution m l g μ θ ω :=
  no_solution_of_μP_le hm hl h₀ h₁ hg hμ.le

/-- If `g ≤ l * sin θ * ω ^ 2`, a solution with zero contact force exists for every `μ`; the
hypothesis `l * sin θ * ω ^ 2 < g` of the paradox cannot be dropped. -/
theorem hasConsistentSolution_of_le (hg : g ≤ l * sin θ * ω ^ 2) :
    HasConsistentSolution m l g μ θ ω :=
  ⟨l * cos θ * ω ^ 2, l * sin θ * ω ^ 2 - g, 0, 0, 0,
    ⟨⟨by ring, by ring, by ring, by ring⟩, le_rfl, sub_nonneg.2 hg, zero_mul _⟩⟩

/-- Below the threshold a consistent solution exists for every angular velocity, so the definitions
are not vacuous. -/
theorem hasConsistentSolution_of_lt (hm : 0 < m) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hμ : μ < μP θ) : HasConsistentSolution m l g μ θ ω := by
  obtain hg | hg := le_or_gt g (l * sin θ * ω ^ 2)
  · exact hasConsistentSolution_of_le hg
  have hB := (contactCoeff_pos_iff h₀ h₁).2 hμ
  obtain ⟨N, hN⟩ : ∃ N, N = m * (g - l * sin θ * ω ^ 2) / contactCoeff μ θ := ⟨_, rfl⟩
  have hN₀ : 0 ≤ N := hN ▸ div_nonneg (mul_nonneg hm.le (sub_pos.2 hg).le) hB.le
  have hNB : N * contactCoeff μ θ = m * (g - l * sin θ * ω ^ 2) := by
    rw [hN, div_mul_cancel₀ _ hB.ne']
  obtain ⟨α, hα⟩ : ∃ α, m * l * α = 3 * N * (μ * sin θ - cos θ) :=
    ⟨3 * N * (μ * sin θ - cos θ) / (m * l), mul_div_cancel₀ _ (mul_pos hm hl).ne'⟩
  refine ⟨μ * N / m + l * cos θ * ω ^ 2 + l * sin θ * α, 0, α, N, μ * N,
    ⟨⟨?_, ?_, ?_, rfl⟩, hN₀, le_rfl, mul_zero N⟩⟩
  · field_simp
    ring
  · unfold contactCoeff at hNB
    linear_combination cos θ * hα - hNB
  · linear_combination l / 3 * hα

/-- Sharp threshold: a consistent solution exists if and only if `μ < μP θ`. -/
theorem hasConsistentSolution_iff (hm : 0 < m) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) : HasConsistentSolution m l g μ θ ω ↔ μ < μP θ :=
  ⟨fun h ↦ not_le.1 fun hμ ↦ no_solution_of_μP_le hm hl h₀ h₁ hg hμ h,
    hasConsistentSolution_of_lt hm hl h₀ h₁⟩

/-- For a non-rotating rod the paradox occurs at some acute angle exactly when `4 / 3 ≤ μ`. -/
theorem exists_paradox_iff (hm : 0 < m) (hl : 0 < l) (hg : 0 < g) :
    (∃ θ, 0 < θ ∧ θ < π / 2 ∧ ¬ HasConsistentSolution m l g μ θ 0) ↔ 4 / 3 ≤ μ := by
  have hg' (θ : ℝ) : l * sin θ * 0 ^ 2 < g := by simpa using hg
  constructor
  · rintro ⟨θ, h₀, h₁, h⟩
    rw [hasConsistentSolution_iff hm hl h₀ h₁ (hg' θ), not_lt] at h
    exact (four_thirds_le_μP h₀ h₁).trans h
  · intro hμ
    exact ⟨arctan 2, arctan_two_pos, arctan_lt_pi_div_two 2, no_solution_of_μP_le hm hl
      arctan_two_pos (arctan_lt_pi_div_two 2) (hg' _) (μP_arctan_two.trans_le hμ)⟩

/-- Numeric check: at `tan θ = 2`, `μ = 1.6` and `ω = 0`, maintained contact would need the normal
force `N = -3.125 * m * g` (literature: `-3.1 * m * g`). -/
theorem normal_force_arctan_two (hl : 0 < l)
    (h : SlidingDynamics m l g 1.6 (arctan 2) 0 a 0 α N F) : N = -3.125 * (m * g) := by
  have hc : cos (arctan 2) ^ 2 = 1 / 5 := by rw [cos_sq_arctan]; norm_num
  have hs : sin (arctan 2) = 2 * cos (arctan 2) := by
    rw [← tan_mul_cos (cos_arctan_pos 2).ne', tan_arctan]
  have hB : contactCoeff 1.6 (arctan 2) = -0.32 := by
    rw [contactCoeff, hs]
    linear_combination (3 - 9.6) * hc
  have := h.normal_accel_eq hl
  rw [hB] at this
  linarith

end LeanPainleve
