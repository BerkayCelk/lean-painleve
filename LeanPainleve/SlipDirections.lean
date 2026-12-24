import Mathlib

/-!
# Sliding directions close to the onset of the paradox

At a given shape let `A` be the normal and `c` the tangential velocity caused by a unit normal
impulse, and let the symmetric map `S` give the tangential velocity caused by a tangential impulse. A
sliding direction `v` is singular if `μ ⟪v, c⟫ = A`. The sign of `turnForm` decides whether the contact
force turns a singular direction towards the paradox (positive) or away from it (negative).
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Up to a positive factor the rate at which the contact force turns the unit direction `v` towards
the paradox. -/
noncomputable def turnForm (S : H →L[ℝ] H) (μ : ℝ) (c v : H) : ℝ := ⟪c - μ • S v, c - ⟪v, c⟫ • v⟫

/-- `turnForm` for the direction `q u + β e`, where `u` is the direction of `c` and `e ⊥ u`. -/
theorem turnForm_eq (S : H →L[ℝ] H) (μ k q β : ℝ) {u e : H} (hu : ⟪u, u⟫ = 1)
    (hue : ⟪u, e⟫ = 0) (hS : ⟪S e, u⟫ = ⟪S u, e⟫) (hq : q ^ 2 + β ^ 2 = 1) :
    turnForm S μ (k • u) (q • u + β • e) =
      k * β * (k * β - μ * (q * β * (⟪S u, u⟫ - ⟪S e, e⟫) - (q ^ 2 - β ^ 2) * ⟪S u, e⟫)) := by
  have heu : ⟪e, u⟫ = 0 := by rw [real_inner_comm, hue]
  simp only [turnForm, map_add, map_smul, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, hu, hue, heu, hS]
  linear_combination (-(k ^ 2) + k * μ * (q * ⟪S u, u⟫ + β * ⟪S u, e⟫)) * hq

/-- Close to the onset a nonzero coupling `σ` gives directions of both kinds. -/
theorem eventually_turn_sign {ι : Type*} {l : Filter ι} {k D σ q : ι → ℝ} {μ : ι → ℝ}
    {k₀ D₀ σ₀ μ₀ : ℝ} (hk : Tendsto k l (𝓝 k₀)) (hD : Tendsto D l (𝓝 D₀)) (hσ : Tendsto σ l (𝓝 σ₀))
    (hμ : Tendsto μ l (𝓝 μ₀)) (hq : Tendsto q l (𝓝 1)) (hq1 : ∀ᶠ i in l, q i < 1) (hk0 : 0 < k₀)
    (hμ0 : 0 < μ₀) (hσ0 : σ₀ ≠ 0) :
    ∀ᶠ i in l, 0 < q i ∧ (∃ β, q i ^ 2 + β ^ 2 = 1 ∧ β ≠ 0 ∧ 0 < k i * β * (k i * β -
        μ i * (q i * β * D i - (q i ^ 2 - β ^ 2) * σ i))) ∧
      ∃ β, q i ^ 2 + β ^ 2 = 1 ∧ β ≠ 0 ∧ k i * β * (k i * β -
        μ i * (q i * β * D i - (q i ^ 2 - β ^ 2) * σ i)) < 0 := by
  have hβ : Tendsto (fun i ↦ √(1 - q i ^ 2)) l (𝓝 0) := by
    have := ((hq.pow 2).const_sub 1).sqrt
    simpa using this
  -- the factor in parentheses for `β` and for `-β`
  have key (s : ℝ) : Tendsto (fun i ↦ k i * (s * √(1 - q i ^ 2)) - μ i * (q i * (s * √(1 - q i ^ 2)) *
      D i - (q i ^ 2 - (s * √(1 - q i ^ 2)) ^ 2) * σ i)) l (𝓝 (μ₀ * σ₀)) := by
    have hs := hβ.const_mul s
    have := (hk.mul hs).sub (hμ.mul (((hq.mul hs).mul hD).sub (((hq.pow 2).sub (hs.pow 2)).mul hσ)))
    simpa using this
  have h0 : ∀ᶠ i in l, 0 < q i := hq.eventually_const_lt one_pos
  have hkpos : ∀ᶠ i in l, 0 < k i := hk.eventually_const_lt hk0
  have hσs : 0 < μ₀ * σ₀ ∨ μ₀ * σ₀ < 0 := by
    rcases lt_or_gt_of_ne hσ0 with h | h
    · exact .inr (mul_neg_of_pos_of_neg hμ0 h)
    · exact .inl (mul_pos hμ0 h)
  have hsq {i} (h1 : 0 < q i) (h2 : q i < 1) : 0 < 1 - q i ^ 2 := by nlinarith
  rcases hσs with h | h
  · filter_upwards [h0, hq1, hkpos, (key 1).eventually_const_lt h, (key (-1)).eventually_const_lt h]
      with i h1 h2 h3 h4 h5
    have h6 := sqrt_pos.2 (hsq h1 h2)
    have h7 := sq_sqrt (hsq h1 h2).le
    refine ⟨h1, ⟨1 * √(1 - q i ^ 2), by linarith, by linarith, mul_pos (by simpa using mul_pos h3 h6) h4⟩,
      ⟨-1 * √(1 - q i ^ 2), by linarith, by linarith, mul_neg_of_neg_of_pos ?_ h5⟩⟩
    linarith [mul_pos h3 h6]
  · filter_upwards [h0, hq1, hkpos, (key 1).eventually_lt_const h, (key (-1)).eventually_lt_const h]
      with i h1 h2 h3 h4 h5
    have h6 := sqrt_pos.2 (hsq h1 h2)
    have h7 := sq_sqrt (hsq h1 h2).le
    refine ⟨h1, ⟨-1 * √(1 - q i ^ 2), by linarith, by linarith, mul_pos_of_neg_of_neg ?_ h5⟩,
      ⟨1 * √(1 - q i ^ 2), by linarith, by linarith, mul_neg_of_pos_of_neg
        (by simpa using mul_pos h3 h6) h4⟩⟩
    linarith [mul_pos h3 h6]

end LeanPainleve
