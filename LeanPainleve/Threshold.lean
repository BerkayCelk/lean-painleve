import Mathlib

/-!
# The Painlevé friction threshold

The critical friction coefficient `μP r l θ` of a body with radius of gyration `r` whose centre of
mass has distance `l` from the contact, and its minimum `μMin r l` over the acute angles.
-/

namespace LeanPainleve

open Real

/-- Critical friction coefficient at angle `θ`, for `0 < θ < π / 2`. -/
noncomputable def μP (r l θ : ℝ) : ℝ := (r ^ 2 + l ^ 2 * cos θ ^ 2) / (l ^ 2 * (sin θ * cos θ))

/-- Minimum of the critical friction coefficient over the acute angles, for `0 < r` and `0 < l`. -/
noncomputable def μMin (r l : ℝ) : ℝ := 2 * r * √(r ^ 2 + l ^ 2) / l ^ 2

variable {r l θ : ℝ}

theorem sin_pos_of_acute (h₀ : 0 < θ) (h₁ : θ < π / 2) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])

theorem cos_pos_of_acute (h₀ : 0 < θ) (h₁ : θ < π / 2) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩

/-- The threshold as a function of `tan θ`. -/
theorem μP_eq_tan (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    μP r l θ = (r ^ 2 * tan θ ^ 2 + (r ^ 2 + l ^ 2)) / (l ^ 2 * tan θ) := by
  have hc := cos_pos_of_acute h₀ h₁
  have ht : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  have hs : sin θ = tan θ * cos θ := (tan_mul_cos hc.ne').symm
  have h := sin_sq_add_cos_sq θ
  rw [hs] at h
  rw [μP, hs, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -(l ^ 2 * tan θ * r ^ 2) * h

/-- `μMin r l` is a lower bound of the threshold. -/
theorem μMin_le_μP (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) : μMin r l ≤ μP r l θ := by
  have ht : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  have hq : √(r ^ 2 + l ^ 2) ^ 2 = r ^ 2 + l ^ 2 := sq_sqrt (by positivity)
  have hq' : l ^ 2 * √(r ^ 2 + l ^ 2) ^ 2 = l ^ 2 * (r ^ 2 + l ^ 2) := by rw [hq]
  rw [μP_eq_tan hl h₀ h₁, μMin, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg (sq_nonneg l) (sq_nonneg (r * tan θ - √(r ^ 2 + l ^ 2)))]

/-- The minimum is attained exactly at `tan θ = √(r ^ 2 + l ^ 2) / r`. -/
theorem μP_eq_μMin_iff (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    μP r l θ = μMin r l ↔ tan θ = √(r ^ 2 + l ^ 2) / r := by
  have ht : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  have hq : √(r ^ 2 + l ^ 2) ^ 2 = r ^ 2 + l ^ 2 := sq_sqrt (by positivity)
  rw [μP_eq_tan hl h₀ h₁, μMin, div_eq_div_iff (by positivity) (by positivity),
    eq_div_iff hr.ne']
  constructor
  · intro h
    have h' : l ^ 2 * (r * tan θ - √(r ^ 2 + l ^ 2)) ^ 2 = 0 := by
      linear_combination h + l ^ 2 * hq
    have h'' := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h').resolve_left (by positivity))
    linarith
  · intro h
    linear_combination l ^ 2 * (tan θ * r - √(r ^ 2 + l ^ 2)) * h - l ^ 2 * hq

/-- The angle at which the threshold is smallest, for `0 < r` and `0 < l`. -/
noncomputable def θMin (r l : ℝ) : ℝ := arctan (√(r ^ 2 + l ^ 2) / r)

theorem θMin_pos (hr : 0 < r) : 0 < θMin r l :=
  arctan_pos.2 (by positivity)

theorem θMin_lt_pi_div_two : θMin r l < π / 2 :=
  arctan_lt_pi_div_two _

theorem μP_θMin (hr : 0 < r) (hl : 0 < l) : μP r l (θMin r l) = μMin r l :=
  (μP_eq_μMin_iff hr hl (θMin_pos hr) θMin_lt_pi_div_two).2 (tan_arctan _)

end LeanPainleve
