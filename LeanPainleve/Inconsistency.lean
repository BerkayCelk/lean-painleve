import LeanPainleve.Defs
import LeanPainleve.Threshold

/-!
# The Painlevé paradox

If `l * sin θ * ω ^ 2 < g` (gravity presses the contact point onto the floor), the sliding body has
a consistent solution exactly when `μ < μP r l θ`.
-/

namespace LeanPainleve

open Real

variable {m r l g μ θ ω a aₙ α N F : ℝ}

/-- Coefficient of the normal force in the normal acceleration of the contact point, times `m`. -/
noncomputable def contactCoeff (r l μ θ : ℝ) : ℝ :=
  1 + l ^ 2 / r ^ 2 * (cos θ * (cos θ - μ * sin θ))

/-- Eliminating `α` and `F`: the normal acceleration is an affine function of `N`. -/
theorem SlidingDynamics.normal_accel_eq (hr : 0 < r)
    (h : SlidingDynamics m r l g μ θ ω a aₙ α N F) :
    m * aₙ = N * contactCoeff r l μ θ - m * (g - l * sin θ * ω ^ 2) := by
  obtain ⟨-, hy, he, rfl⟩ := h
  have hα : m * α = l / r ^ 2 * (μ * N * sin θ - N * cos θ) := by
    field_simp
    linear_combination he
  unfold contactCoeff
  linear_combination hy - l * cos θ * hα

/-- The coefficient in terms of the distance of `μ` from the threshold. -/
theorem contactCoeff_eq (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    contactCoeff r l μ θ = l ^ 2 / r ^ 2 * (sin θ * cos θ) * (μP r l θ - μ) := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  rw [contactCoeff, μP]
  field_simp
  ring

theorem contactCoeff_factor_pos (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    0 < l ^ 2 / r ^ 2 * (sin θ * cos θ) := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  positivity

theorem contactCoeff_pos_iff (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    0 < contactCoeff r l μ θ ↔ μ < μP r l θ := by
  rw [contactCoeff_eq hr hl h₀ h₁, mul_pos_iff_of_pos_left (contactCoeff_factor_pos hr hl h₀ h₁),
    sub_pos]

theorem contactCoeff_nonpos_iff (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2) :
    contactCoeff r l μ θ ≤ 0 ↔ μP r l θ ≤ μ := by
  rw [← not_lt, contactCoeff_pos_iff hr hl h₀ h₁, not_lt]

/-- **Painlevé paradox**, including the critical value: if gravity presses the contact point onto
the floor (`l * sin θ * ω ^ 2 < g`), there is no consistent solution for `μP r l θ ≤ μ`. -/
theorem no_solution_of_μP_le (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) (hμ : μP r l θ ≤ μ) : ¬ HasConsistentSolution m r l g μ θ ω := by
  rintro ⟨a, aₙ, α, N, F, h⟩
  have hB := (contactCoeff_nonpos_iff hr hl h₀ h₁).2 hμ
  have hN := mul_nonpos_of_nonneg_of_nonpos h.normal_nonneg hB
  have ha := mul_nonneg hm.le h.accel_nonneg
  linarith [h.normal_accel_eq hr, mul_pos hm (sub_pos.2 hg)]

/-- **Painlevé paradox**: if gravity presses the contact point onto the floor
(`l * sin θ * ω ^ 2 < g`), there is no consistent solution for `μ > μP r l θ`. -/
theorem painleve_paradox (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ) (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) (hμ : μP r l θ < μ) : ¬ HasConsistentSolution m r l g μ θ ω :=
  no_solution_of_μP_le hm hr hl h₀ h₁ hg hμ.le

/-- If `g ≤ l * sin θ * ω ^ 2`, a solution with zero contact force exists for every `μ`; the
hypothesis `l * sin θ * ω ^ 2 < g` of the paradox cannot be dropped. -/
theorem hasConsistentSolution_of_le (hg : g ≤ l * sin θ * ω ^ 2) :
    HasConsistentSolution m r l g μ θ ω :=
  ⟨l * cos θ * ω ^ 2, l * sin θ * ω ^ 2 - g, 0, 0, 0,
    ⟨⟨by ring, by ring, by ring, by ring⟩, le_rfl, sub_nonneg.2 hg, zero_mul _⟩⟩

/-- Below the threshold a consistent solution exists for every angular velocity, so the definitions
are not vacuous. -/
theorem hasConsistentSolution_of_lt (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ)
    (h₁ : θ < π / 2) (hμ : μ < μP r l θ) : HasConsistentSolution m r l g μ θ ω := by
  obtain hg | hg := le_or_gt g (l * sin θ * ω ^ 2)
  · exact hasConsistentSolution_of_le hg
  have hB := (contactCoeff_pos_iff hr hl h₀ h₁).2 hμ
  obtain ⟨N, hN⟩ : ∃ N, N = m * (g - l * sin θ * ω ^ 2) / contactCoeff r l μ θ := ⟨_, rfl⟩
  have hN₀ : 0 ≤ N := hN ▸ div_nonneg (mul_nonneg hm.le (sub_pos.2 hg).le) hB.le
  have hNB : N * contactCoeff r l μ θ = m * (g - l * sin θ * ω ^ 2) := by
    rw [hN, div_mul_cancel₀ _ hB.ne']
  obtain ⟨α, hα⟩ : ∃ α, m * r ^ 2 * α = l * N * (μ * sin θ - cos θ) :=
    ⟨l * N * (μ * sin θ - cos θ) / (m * r ^ 2), mul_div_cancel₀ _ (by positivity)⟩
  have hα' : m * α = l / r ^ 2 * (N * (μ * sin θ - cos θ)) := by
    field_simp
    linear_combination hα
  refine ⟨μ * N / m + l * cos θ * ω ^ 2 + l * sin θ * α, 0, α, N, μ * N,
    ⟨⟨?_, ?_, ?_, rfl⟩, hN₀, le_rfl, mul_zero N⟩⟩
  · field_simp
    ring
  · unfold contactCoeff at hNB
    linear_combination l * cos θ * hα' - hNB
  · linear_combination hα

/-- Sharp threshold: if `l * sin θ * ω ^ 2 < g`, a consistent solution exists if and only if
`μ < μP r l θ`. -/
theorem hasConsistentSolution_iff (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (h₀ : 0 < θ)
    (h₁ : θ < π / 2)
    (hg : l * sin θ * ω ^ 2 < g) : HasConsistentSolution m r l g μ θ ω ↔ μ < μP r l θ :=
  ⟨fun h ↦ not_le.1 fun hμ ↦ no_solution_of_μP_le hm hr hl h₀ h₁ hg hμ h,
    hasConsistentSolution_of_lt hm hr hl h₀ h₁⟩

/-- For a non-rotating body the paradox occurs at some acute angle exactly when `μMin r l ≤ μ`. -/
theorem exists_paradox_iff (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) :
    (∃ θ, 0 < θ ∧ θ < π / 2 ∧ ¬ HasConsistentSolution m r l g μ θ 0) ↔ μMin r l ≤ μ := by
  have hg' (θ : ℝ) : l * sin θ * 0 ^ 2 < g := by simpa using hg
  constructor
  · rintro ⟨θ, h₀, h₁, h⟩
    rw [hasConsistentSolution_iff hm hr hl h₀ h₁ (hg' θ), not_lt] at h
    exact (μMin_le_μP hl h₀ h₁).trans h
  · intro hμ
    exact ⟨θMin r l, θMin_pos hr, θMin_lt_pi_div_two, no_solution_of_μP_le hm hr hl
      (θMin_pos hr) θMin_lt_pi_div_two (hg' _) ((μP_θMin hr hl).trans_le hμ)⟩

end LeanPainleve
