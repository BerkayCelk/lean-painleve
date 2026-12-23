import LeanPainleve.Inconsistency

/-!
# The uniform rod

A uniform rod of length `2 * l` touching the floor with its end has radius of gyration `l / √3`.
Its threshold is `(1 / 3 + cos θ ^ 2) / (sin θ * cos θ)`, with minimum `4 / 3` at `tan θ = 2`.
-/

namespace LeanPainleve

open Real

/-- Radius of gyration of the uniform rod of length `2 * l` about its centre of mass. -/
noncomputable def rodRadius (l : ℝ) : ℝ := l / √3

variable {m l g μ θ ω a α N F : ℝ}

theorem rodRadius_pos (hl : 0 < l) : 0 < rodRadius l := by
  unfold rodRadius
  positivity

theorem rodRadius_sq (l : ℝ) : rodRadius l ^ 2 = l ^ 2 / 3 := by
  rw [rodRadius, div_pow, sq_sqrt (by norm_num)]

theorem sqrt_rodRadius (hl : 0 < l) : √(rodRadius l ^ 2 + l ^ 2) = 2 * rodRadius l := by
  rw [show rodRadius l ^ 2 + l ^ 2 = (2 * rodRadius l) ^ 2 by rw [mul_pow, rodRadius_sq]; ring]
  exact sqrt_sq (mul_pos two_pos (rodRadius_pos hl)).le

/-- Critical friction coefficient of the uniform rod; it does not depend on the length. -/
theorem μP_rod (hl : 0 < l) :
    μP (rodRadius l) l θ = (1 / 3 + cos θ ^ 2) / (sin θ * cos θ) := by
  rw [μP, rodRadius_sq, ← mul_div_mul_left (1 / 3 + cos θ ^ 2) _ (pow_pos hl 2).ne']
  congr 1
  ring

theorem μMin_rod (hl : 0 < l) : μMin (rodRadius l) l = 4 / 3 := by
  rw [μMin, sqrt_rodRadius hl, div_eq_iff (by positivity)]
  linear_combination 4 * rodRadius_sq l

/-- The threshold of the uniform rod is at least `4 / 3` at every acute angle. -/
theorem four_thirds_le_μP (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    4 / 3 ≤ μP (rodRadius l) l θ := by
  rw [← μMin_rod hl]
  exact μMin_le_μP hl h₀ h₁

/-- The minimum `4 / 3` is attained exactly at `tan θ = 2`. -/
theorem μP_eq_four_thirds_iff (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    μP (rodRadius l) l θ = 4 / 3 ↔ tan θ = 2 := by
  have hr := rodRadius_pos hl
  rw [← μMin_rod hl, μP_eq_μMin_iff hr hl h₀ h₁, sqrt_rodRadius hl, mul_div_cancel_right₀ _ hr.ne']

/-- **Painlevé paradox** for the uniform rod. -/
theorem rod_paradox (hm : 0 < m) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) (hμ : (1 / 3 + cos θ ^ 2) / (sin θ * cos θ) < μ) :
    ¬ HasConsistentSolution m (rodRadius l) l g μ θ ω := by
  rw [← μP_rod hl] at hμ
  exact painleve_paradox hm (rodRadius_pos hl) hl h₀ h₁ hg hμ

/-- A non-rotating uniform rod has the paradox at some acute angle exactly when `4 / 3 ≤ μ`. -/
theorem exists_rod_paradox_iff (hm : 0 < m) (hl : 0 < l) (hg : 0 < g) :
    (∃ θ, 0 < θ ∧ θ < π / 2 ∧ ¬ HasConsistentSolution m (rodRadius l) l g μ θ 0) ↔
      4 / 3 ≤ μ := by
  rw [← μMin_rod hl]
  exact exists_paradox_iff hm (rodRadius_pos hl) hl hg

/-- The hypotheses can be satisfied: the same rod at `tan θ = 2` has a consistent solution for
`μ = 1` and none for `μ = 1.6`. -/
theorem rod_example :
    HasConsistentSolution 1 (rodRadius 1) 1 1 1 (arctan 2) 0 ∧
      ¬ HasConsistentSolution 1 (rodRadius 1) 1 1 1.6 (arctan 2) 0 := by
  have h₀ : 0 < arctan 2 := arctan_pos.2 two_pos
  have h₁ := arctan_lt_pi_div_two 2
  have hμ := (μP_eq_four_thirds_iff one_pos h₀ h₁).2 (tan_arctan 2)
  have hr := rodRadius_pos one_pos
  constructor
  · exact hasConsistentSolution_of_lt one_pos hr one_pos h₀ h₁ (by rw [hμ]; norm_num)
  · exact painleve_paradox one_pos hr one_pos h₀ h₁ (by norm_num) (by rw [hμ]; norm_num)

/-- Numeric check: at `tan θ = 2`, `μ = 1.6` and `ω = 0`, maintained contact would need the normal
force `N = -3.125 * m * g`. -/
theorem normal_force_arctan_two (hl : 0 < l)
    (h : SlidingDynamics m (rodRadius l) l g 1.6 (arctan 2) 0 a 0 α N F) :
    N = -3.125 * (m * g) := by
  have hc : cos (arctan 2) ^ 2 = 1 / 5 := by rw [cos_sq_arctan]; norm_num
  have hs : sin (arctan 2) = 2 * cos (arctan 2) := by
    rw [← tan_mul_cos (cos_arctan_pos 2).ne', tan_arctan]
  have hB : contactCoeff (rodRadius l) l 1.6 (arctan 2) = -0.32 := by
    have hq : l ^ 2 / rodRadius l ^ 2 = 3 := by rw [rodRadius_sq]; field_simp
    rw [contactCoeff, hq, hs]
    linear_combination (3 - 9.6) * hc
  have := h.normal_accel_eq (rodRadius_pos hl)
  rw [hB] at this
  linarith

end LeanPainleve
