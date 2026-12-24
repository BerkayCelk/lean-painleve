import Mathlib

/-!
# One time step with contact impulses

A planar body has one contact point. `u₀` and `v₀` are the tangential and normal velocity that the
contact point would have at the end of a time step without contact. The contact impulse
`(Λt, Λn)` changes them by a positive definite matrix with entries `A`, `B`, `C`. The impulse obeys
Coulomb's law with the velocity at the end of the step, and the impact is inelastic.

Such a step always has a solution, and only one if the contact point would enter the floor.
-/

namespace LeanPainleve

variable {A B C μ u₀ v₀ Λt Λn u v : ℝ}

/-- An impulse `(Λt, Λn)` and final velocities `(u, v)` of the contact point that satisfy the
impulse equations, unilateral contact and Coulomb's law. -/
structure ContactStep (A B C μ u₀ v₀ Λt Λn u v : ℝ) : Prop where
  tangential : u = u₀ + A * Λt + B * Λn
  normal : v = v₀ + B * Λt + C * Λn
  impulse_nonneg : 0 ≤ Λn
  velocity_nonneg : 0 ≤ v
  complementarity : Λn * v = 0
  cone : |Λt| ≤ μ * Λn
  slides_left : u < 0 → Λt = μ * Λn
  slides_right : 0 < u → Λt = -(μ * Λn)

/-- Relation between the criteria for sliding to the left and to the right. -/
theorem contactStep_identity (A B C μ u₀ v₀ : ℝ) :
    (u₀ * (C - μ * B) + (A * μ - B) * v₀) * (C + μ * B) =
      (u₀ * (C + μ * B) - (A * μ + B) * v₀) * (C - μ * B) + 2 * μ * (A * C - B ^ 2) * v₀ := by
  ring

/-- **A time step with contact impulses always has a solution.** -/
theorem exists_contactStep (hC : 0 < C) (hD : B ^ 2 < A * C) (hμ : 0 ≤ μ) (u₀ v₀ : ℝ) :
    ∃ Λt Λn u v, ContactStep A B C μ u₀ v₀ Λt Λn u v := by
  obtain hv | hv := le_or_gt 0 v₀
  · exact ⟨0, 0, u₀, v₀, by ring, by ring, le_rfl, hv, by ring, by simp, by simp, by simp⟩
  have hdet : 0 < A * C - B ^ 2 := by linarith
  have key := contactStep_identity A B C μ u₀ v₀
  have hneg : 2 * μ * (A * C - B ^ 2) * v₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hv.le
  by_cases hL : u₀ * (C + μ * B) - (A * μ + B) * v₀ < 0 ∧ 0 < C + μ * B
  · obtain ⟨h1, h2⟩ := hL
    have h2' := h2.ne'
    have hn : 0 < -v₀ / (C + μ * B) := div_pos (by linarith) h2
    have hu : u₀ + A * (μ * (-v₀ / (C + μ * B))) + B * (-v₀ / (C + μ * B)) < 0 := by
      have : u₀ + A * (μ * (-v₀ / (C + μ * B))) + B * (-v₀ / (C + μ * B)) =
          (u₀ * (C + μ * B) - (A * μ + B) * v₀) / (C + μ * B) := by field_simp; ring
      rw [this]
      exact div_neg_of_neg_of_pos h1 h2
    refine ⟨μ * (-v₀ / (C + μ * B)), -v₀ / (C + μ * B), _, 0, rfl, ?_, hn.le, le_rfl, by simp, ?_,
      fun _ ↦ rfl, fun h ↦ absurd h hu.not_gt⟩
    · linear_combination -(div_mul_cancel₀ (-v₀) h2')
    · rw [abs_of_nonneg (mul_nonneg hμ hn.le)]
  by_cases hR : 0 < u₀ * (C - μ * B) + (A * μ - B) * v₀ ∧ 0 < C - μ * B
  · obtain ⟨h1, h2⟩ := hR
    have h2' := h2.ne'
    have hn : 0 < -v₀ / (C - μ * B) := div_pos (by linarith) h2
    have hu : 0 < u₀ + A * (-(μ * (-v₀ / (C - μ * B)))) + B * (-v₀ / (C - μ * B)) := by
      have : u₀ + A * (-(μ * (-v₀ / (C - μ * B)))) + B * (-v₀ / (C - μ * B)) =
          (u₀ * (C - μ * B) + (A * μ - B) * v₀) / (C - μ * B) := by field_simp; ring
      rw [this]
      exact div_pos h1 h2
    refine ⟨-(μ * (-v₀ / (C - μ * B))), -v₀ / (C - μ * B), _, 0, rfl, ?_, hn.le,
      le_rfl, by simp, ?_, fun h ↦ absurd h hu.not_gt, fun _ ↦ rfl⟩
    · linear_combination -(div_mul_cancel₀ (-v₀) h2')
    · rw [abs_neg, abs_of_nonneg (mul_nonneg hμ hn.le)]
  have h1 : 0 ≤ u₀ * (C + μ * B) - (A * μ + B) * v₀ := by
    by_contra! h
    have h2 : C + μ * B ≤ 0 := by by_contra! h'; exact hL ⟨h, h'⟩
    have h3 : 0 < C - μ * B := by linarith
    have h4 : u₀ * (C - μ * B) + (A * μ - B) * v₀ ≤ 0 := by
      by_contra! h'; exact hR ⟨h', h3⟩
    linarith [mul_nonneg_of_nonpos_of_nonpos h4 h2, mul_neg_of_neg_of_pos h h3]
  have h2 : u₀ * (C - μ * B) + (A * μ - B) * v₀ ≤ 0 := by
    by_contra! h
    have h2 : C - μ * B ≤ 0 := by by_contra! h'; exact hR ⟨h, h'⟩
    have h3 : 0 < C + μ * B := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h2, mul_pos h h3]
  have h3 : 0 ≤ B * u₀ - A * v₀ := by
    obtain h | h := hμ.eq_or_lt
    · subst h
      have h4 : C * u₀ = B * v₀ := by linarith
      have h5 : C * (B * u₀ - A * v₀) = -(A * C - B ^ 2) * v₀ := by linear_combination B * h4
      have h6 : 0 < C * (B * u₀ - A * v₀) := by
        rw [h5]; exact mul_pos_of_neg_of_neg (by linarith) hv
      exact ((mul_pos_iff_of_pos_left hC).1 h6).le
    · have : 0 ≤ (2 * μ) * (B * u₀ - A * v₀) := by linarith
      exact nonneg_of_mul_nonneg_right this (by linarith)
  have hdet' := hdet.ne'
  refine ⟨(B * v₀ - C * u₀) / (A * C - B ^ 2), (B * u₀ - A * v₀) / (A * C - B ^ 2), 0, 0, ?_, ?_,
    div_nonneg h3 hdet.le, le_rfl, by simp, ?_, by simp, by simp⟩
  · field_simp; ring
  · refine mul_right_cancel₀ hdet' ?_
    linear_combination -(B * div_mul_cancel₀ (B * v₀ - C * u₀) hdet') -
      C * div_mul_cancel₀ (B * u₀ - A * v₀) hdet'
  · rw [← mul_div_assoc, abs_div, abs_of_pos hdet]
    gcongr
    rw [abs_le]
    constructor <;> linarith

section

variable (h : ContactStep A B C μ u₀ v₀ Λt Λn u v)
include h

theorem ContactStep.impulse_pos (hv : v₀ < 0) : 0 < Λn := by
  refine h.impulse_nonneg.lt_of_ne fun h0 ↦ ?_
  have h1 := h.cone
  rw [← h0, mul_zero, abs_nonpos_iff] at h1
  have h2 := h.normal
  rw [← h0, h1] at h2
  linarith [h.velocity_nonneg]

theorem ContactStep.velocity_eq_zero (hv : v₀ < 0) : v = 0 :=
  (mul_eq_zero.1 h.complementarity).resolve_left (h.impulse_pos hv).ne'

/-- Sliding to the left at the end of the step. -/
theorem ContactStep.of_neg (hv : v₀ < 0) (hu : u < 0) :
    u₀ * (C + μ * B) - (A * μ + B) * v₀ < 0 ∧ 0 < C + μ * B ∧ Λn * (C + μ * B) = -v₀ := by
  have hn := h.impulse_pos hv
  have h1 := h.normal
  have h2 := h.tangential
  rw [h.velocity_eq_zero hv, h.slides_left hu] at h1
  rw [h.slides_left hu] at h2
  have h3 : Λn * (C + μ * B) = -v₀ := by linarith
  have h4 : 0 < C + μ * B := (mul_pos_iff_of_pos_left hn).1 (by rw [h3]; linarith)
  refine ⟨?_, h4, h3⟩
  have : u₀ * (C + μ * B) - (A * μ + B) * v₀ = u * (C + μ * B) := by
    rw [h2]; linear_combination -(A * μ + B) * h3
  rw [this]
  exact mul_neg_of_neg_of_pos hu h4

/-- Sliding to the right at the end of the step. -/
theorem ContactStep.of_pos (hv : v₀ < 0) (hu : 0 < u) :
    0 < u₀ * (C - μ * B) + (A * μ - B) * v₀ ∧ 0 < C - μ * B ∧ Λn * (C - μ * B) = -v₀ := by
  have hn := h.impulse_pos hv
  have h1 := h.normal
  have h2 := h.tangential
  rw [h.velocity_eq_zero hv, h.slides_right hu] at h1
  rw [h.slides_right hu] at h2
  have h3 : Λn * (C - μ * B) = -v₀ := by linarith
  have h4 : 0 < C - μ * B := (mul_pos_iff_of_pos_left hn).1 (by rw [h3]; linarith)
  refine ⟨?_, h4, h3⟩
  have : u₀ * (C - μ * B) + (A * μ - B) * v₀ = u * (C - μ * B) := by
    rw [h2]; linear_combination -(B - A * μ) * h3
  rw [this]
  exact mul_pos hu h4

/-- The contact point is at rest at the end of the step. -/
theorem ContactStep.of_eq_zero (hv : v₀ < 0) (hu : u = 0) :
    Λt * (A * C - B ^ 2) = B * v₀ - C * u₀ ∧ Λn * (A * C - B ^ 2) = B * u₀ - A * v₀ := by
  have h1 := h.normal
  have h2 := h.tangential
  rw [h.velocity_eq_zero hv] at h1
  rw [hu] at h2
  constructor
  · linear_combination B * h1 - C * h2
  · linear_combination B * h2 - A * h1

theorem ContactStep.not_neg_of_eq_zero (hD : B ^ 2 < A * C) (hv : v₀ < 0) (hu : u = 0) :
    0 ≤ u₀ * (C + μ * B) - (A * μ + B) * v₀ ∧ u₀ * (C - μ * B) + (A * μ - B) * v₀ ≤ 0 := by
  obtain ⟨h1, h2⟩ := h.of_eq_zero hv hu
  have hdet : 0 < A * C - B ^ 2 := by linarith
  obtain ⟨h3, h4⟩ := abs_le.1 h.cone
  have h5 : u₀ * (C + μ * B) - (A * μ + B) * v₀ = (μ * Λn - Λt) * (A * C - B ^ 2) := by
    linear_combination h1 - μ * h2
  have h6 : u₀ * (C - μ * B) + (A * μ - B) * v₀ = -((Λt + μ * Λn) * (A * C - B ^ 2)) := by
    linear_combination h1 + μ * h2
  rw [h5, h6]
  exact ⟨mul_nonneg (by linarith) hdet.le, neg_nonpos.2 (mul_nonneg (by linarith) hdet.le)⟩

/-- **The step is unique if the contact point would enter the floor.** -/
theorem ContactStep.unique {Λt' Λn' u' v' : ℝ} (h' : ContactStep A B C μ u₀ v₀ Λt' Λn' u' v')
    (hD : B ^ 2 < A * C) (hμ : 0 ≤ μ) (hv : v₀ < 0) :
    Λt' = Λt ∧ Λn' = Λn ∧ u' = u ∧ v' = v := by
  have hdet : 0 < A * C - B ^ 2 := by linarith
  have key := contactStep_identity A B C μ u₀ v₀
  have hneg : 2 * μ * (A * C - B ^ 2) * v₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hv.le
  suffices h0 : Λt' = Λt ∧ Λn' = Λn by
    refine ⟨h0.1, h0.2, ?_, by rw [h.velocity_eq_zero hv, h'.velocity_eq_zero hv]⟩
    rw [h.tangential, h'.tangential, h0.1, h0.2]
  obtain hu | hu | hu := lt_trichotomy u 0 <;> obtain hu' | hu' | hu' := lt_trichotomy u' 0
  · obtain ⟨-, h1, h2⟩ := h.of_neg hv hu
    obtain ⟨-, -, h3⟩ := h'.of_neg hv hu'
    have h4 : Λn' = Λn := mul_right_cancel₀ h1.ne' (h3.trans h2.symm)
    exact ⟨by rw [h.slides_left hu, h'.slides_left hu', h4], h4⟩
  · exact absurd (h.of_neg hv hu).1 (h'.not_neg_of_eq_zero hD hv hu').1.not_gt
  · obtain ⟨h1, h2, -⟩ := h.of_neg hv hu
    obtain ⟨h3, h4, -⟩ := h'.of_pos hv hu'
    linarith [mul_pos h3 h2, mul_neg_of_neg_of_pos h1 h4]
  · exact absurd (h'.of_neg hv hu').1 (h.not_neg_of_eq_zero hD hv hu).1.not_gt
  · obtain ⟨h1, h2⟩ := h.of_eq_zero hv hu
    obtain ⟨h3, h4⟩ := h'.of_eq_zero hv hu'
    exact ⟨mul_right_cancel₀ hdet.ne' (h3.trans h1.symm),
      mul_right_cancel₀ hdet.ne' (h4.trans h2.symm)⟩
  · exact absurd (h'.of_pos hv hu').1 (h.not_neg_of_eq_zero hD hv hu).2.not_gt
  · obtain ⟨h1, h2, -⟩ := h'.of_neg hv hu'
    obtain ⟨h3, h4, -⟩ := h.of_pos hv hu
    linarith [mul_pos h3 h2, mul_neg_of_neg_of_pos h1 h4]
  · exact absurd (h.of_pos hv hu).1 (h'.not_neg_of_eq_zero hD hv hu').2.not_gt
  · obtain ⟨-, h1, h2⟩ := h.of_pos hv hu
    obtain ⟨-, -, h3⟩ := h'.of_pos hv hu'
    have h4 : Λn' = Λn := mul_right_cancel₀ h1.ne' (h3.trans h2.symm)
    exact ⟨by rw [h.slides_right hu, h'.slides_right hu', h4], h4⟩

/-- If sliding to the left is possible, it is what happens. -/
theorem ContactStep.neg_of (hD : B ^ 2 < A * C) (hμ : 0 ≤ μ) (hv : v₀ < 0) (hp : 0 < C + μ * B)
    (hP : u₀ * (C + μ * B) - (A * μ + B) * v₀ < 0) : u < 0 := by
  by_contra! hu
  obtain hu | hu := hu.eq_or_lt
  · exact absurd hP (h.not_neg_of_eq_zero hD hv hu.symm).1.not_gt
  · obtain ⟨h3, h4, -⟩ := h.of_pos hv hu
    have h5 : 2 * μ * (A * C - B ^ 2) * v₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (by linarith)) hv.le
    linarith [mul_pos h3 hp, mul_neg_of_neg_of_pos hP h4, contactStep_identity A B C μ u₀ v₀]

/-- If no sliding is possible, the contact point is at rest at the end of the step. -/
theorem ContactStep.eq_zero_of (hv : v₀ < 0) (hp : C + μ * B ≤ 0)
    (hR : u₀ * (C - μ * B) + (A * μ - B) * v₀ ≤ 0) : u = 0 := by
  obtain hu | hu | hu := lt_trichotomy u 0
  · exact absurd (h.of_neg hv hu).2.1 hp.not_gt
  · exact hu
  · exact absurd (h.of_pos hv hu).1 hR.not_gt

end

end LeanPainleve
