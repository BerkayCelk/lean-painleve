import Mathlib

/-!
# Warm-up: singularities of the planar 2R arm
-/

namespace LeanPainleve

/-- Determinant of the planar 2R Jacobian. -/
noncomputable def detJ (l₁ l₂ θ₂ : ℝ) : ℝ := l₁ * l₂ * Real.sin θ₂

/-- The planar 2R arm is singular exactly when `sin θ₂ = 0` (arm stretched or folded). -/
theorem detJ_zero_iff (l₁ l₂ : ℝ) (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (θ₂ : ℝ) :
    detJ l₁ l₂ θ₂ = 0 ↔ Real.sin θ₂ = 0 := by
  simp [detJ, h₁, h₂]

end LeanPainleve
