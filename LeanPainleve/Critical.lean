import LeanPainleve.UniformRod

/-!
# The critical friction coefficient for motions

`μCrit r l` is the friction coefficient above which a sliding motion can reach the Painlevé
threshold, see `LeanPainleve/Unreachable.lean`. This file contains the algebra: the position of
`μCrit` relative to `μMin`, and a factorisation of `contactCoeff` in terms of `tan θ`.
-/

namespace LeanPainleve

open Real

variable {r l μ θ θs : ℝ}

/-- Critical friction coefficient for reaching the threshold, for `0 < r` and `0 < l`. -/
noncomputable def μCrit (r l : ℝ) : ℝ := 2 / √3 * μMin r l

/-- For the uniform rod this is the value `8 / (3 * √3)` of Génot and Brogliato. -/
theorem μCrit_rod (hl : 0 < l) : μCrit (rodRadius l) l = 8 / (3 * √3) := by
  rw [μCrit, μMin_rod hl]
  field_simp
  norm_num

theorem μMin_lt_μCrit (hr : 0 < r) (hl : 0 < l) : μMin r l < μCrit r l := by
  have h : 0 < μMin r l := by unfold μMin; positivity
  have h3 : √3 < 2 := (sqrt_lt' two_pos).2 (by norm_num)
  have : 1 < 2 / √3 := (one_lt_div (by positivity)).2 h3
  rw [μCrit]
  nlinarith

/-- The angles where the threshold equals `μ` are the roots of a quadratic equation in `tan θ`. -/
theorem μP_eq_iff (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    μP r l θ = μ ↔ μ * l ^ 2 * tan θ = r ^ 2 * tan θ ^ 2 + (r ^ 2 + l ^ 2) := by
  have ht : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  rw [μP_eq_tan hl h₀ h₁, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- If the threshold equals `μ` at `θs`, then `contactCoeff` factors; the second root is
`(r ^ 2 + l ^ 2) / (r ^ 2 * tan θs)`. -/
theorem contactCoeff_eq_mul (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θs) (h₁ : θs < π / 2)
    (hμ : μP r l θs = μ) (hc : cos θ ≠ 0) :
    contactCoeff r l μ θ =
      cos θ ^ 2 * ((tan θ - tan θs) * (tan θ - (r ^ 2 + l ^ 2) / (r ^ 2 * tan θs))) := by
  have ht : 0 < tan θs := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  have h := (μP_eq_iff hl h₀ h₁).1 hμ
  have hs : sin θ = tan θ * cos θ := (tan_mul_cos hc).symm
  have h1 : 1 = cos θ ^ 2 * (1 + tan θ ^ 2) := by
    have := sin_sq_add_cos_sq θ
    rw [hs] at this
    linarith
  have h2 : μ = (r ^ 2 * tan θs ^ 2 + (r ^ 2 + l ^ 2)) / (l ^ 2 * tan θs) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [contactCoeff, hs, h2]
  nth_rewrite 1 [h1]
  field_simp
  ring

/-- Up to `μCrit` the threshold is met only at angles with `tan θ ^ 2 ≥ (r ^ 2 + l ^ 2) / (3 r ^ 2)`,
a third of the value at the minimum. -/
theorem le_tan_sq_of_le_μCrit (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hμ : μP r l θ ≤ μCrit r l) : r ^ 2 + l ^ 2 ≤ 3 * (r ^ 2 * tan θ ^ 2) := by
  have ht : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have hq : √(r ^ 2 + l ^ 2) ^ 2 = r ^ 2 + l ^ 2 := sq_sqrt (by positivity)
  have hq' : 0 < √(r ^ 2 + l ^ 2) := by positivity
  rw [μP_eq_tan hl h₀ h₁, μCrit, μMin, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)] at hμ
  have hμ' : (r ^ 2 * tan θ ^ 2 + √(r ^ 2 + l ^ 2) ^ 2) * (√3 * l ^ 2) ≤
      2 * (2 * r * √(r ^ 2 + l ^ 2)) * (l ^ 2 * tan θ) := by rwa [hq]
  rw [← hq]
  generalize √(r ^ 2 + l ^ 2) = q at hμ' hq'
  obtain ⟨x, hx⟩ : ∃ x, x = r * tan θ := ⟨_, rfl⟩
  have key : (√3 * x - q) * (√3 * q - x) ≥ 0 := by
    have : l ^ 2 * ((√3 * x - q) * (√3 * q - x)) ≥ 0 := by
      have e : l ^ 2 * ((√3 * x - q) * (√3 * q - x)) =
          2 * (2 * r * q) * (l ^ 2 * tan θ) - (r ^ 2 * tan θ ^ 2 + q ^ 2) * (√3 * l ^ 2) := by
        rw [hx]
        linear_combination l ^ 2 * r * tan θ * q * h3
      rw [e]
      linarith
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hxp : 0 < x := by rw [hx]; positivity
  have : q ≤ √3 * x := by
    by_contra hcon
    push Not at hcon
    have : 0 < √3 * q - x := by nlinarith
    nlinarith
  calc q ^ 2 ≤ (√3 * x) ^ 2 := by gcongr
    _ = 3 * (r ^ 2 * tan θ ^ 2) := by rw [mul_pow, h3, hx, mul_pow]

end LeanPainleve
