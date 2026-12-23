import Mathlib

/-!
# The Painlevé friction threshold

The critical friction coefficient `μP θ` of the uniform rod, and its minimum `4 / 3` over
the acute angles, attained at `tan θ = 2`.
-/

namespace LeanPainleve

open Real

/-- Critical friction coefficient of the uniform rod at angle `θ`, for `0 < θ < π / 2`. -/
noncomputable def μP (θ : ℝ) : ℝ := (1 / 3 + cos θ ^ 2) / (sin θ * cos θ)

theorem sin_pos_of_acute {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π / 2) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])

theorem cos_pos_of_acute {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π / 2) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩

/-- The threshold as a function of `tan θ`. -/
theorem μP_eq_tan {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    μP θ = (tan θ ^ 2 + 4) / (3 * tan θ) := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  rw [μP, tan_eq_sin_div_cos]
  field_simp
  linear_combination -sin_sq_add_cos_sq θ

/-- The threshold is at least `4 / 3` at every acute angle. -/
theorem four_thirds_le_μP {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π / 2) : 4 / 3 ≤ μP θ := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  rw [μP, le_div_iff₀ (mul_pos hs hc)]
  nlinarith [sq_nonneg (sin θ - 2 * cos θ), sin_sq_add_cos_sq θ]

/-- The minimum `4 / 3` is attained exactly at `tan θ = 2`. -/
theorem μP_eq_four_thirds_iff {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    μP θ = 4 / 3 ↔ tan θ = 2 := by
  have ht : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  rw [μP_eq_tan h₀ h₁, div_eq_iff (by positivity)]
  constructor
  · intro h
    have h' : (tan θ - 2) ^ 2 = 0 := by linear_combination h
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h']
  · intro h
    rw [h]; norm_num

theorem arctan_two_pos : 0 < arctan 2 := arctan_pos.2 two_pos

theorem μP_arctan_two : μP (arctan 2) = 4 / 3 :=
  (μP_eq_four_thirds_iff arctan_two_pos (arctan_lt_pi_div_two 2)).2 (tan_arctan 2)

end LeanPainleve
