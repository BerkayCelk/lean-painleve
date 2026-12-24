import LeanPainleve.RigidBodyMotion
import LeanPainleve.SlipDirections

/-!
# The critical friction coefficient of a rigid body in space

The response `resp` of the velocity of `P` to an impulse at `P` is a positive definite symmetric map.
Its smallest eigenvalue is `1 / m`, with eigenvector `d`; its largest one is its norm. The paradox occurs
for some orientation and sliding direction from the friction coefficient `μMin` on, a function of these
two numbers.

In the plane a diverging force needs a larger friction coefficient. In space it does not: for **every**
rigid body and every `μ > μMin` there are slip motions whose normal force tends to infinity.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

/-- Every vector in terms of two orthonormal vectors and their cross product. -/
theorem norm_sq_frame {n u : V3} (hn : ⟪n, n⟫ = 1) (hu : ⟪u, u⟫ = 1) (hnu : ⟪n, u⟫ = 0) (x : V3) :
    ⟪x, x⟫ = ⟪x, n⟫ ^ 2 + ⟪x, u⟫ ^ 2 + ⟪x, n ×₃ u⟫ ^ 2 := by
  have key : ⟪x, n ×₃ u⟫ ^ 2 = ⟪x, x⟫ * (⟪n, n⟫ * ⟪u, u⟫ - ⟪n, u⟫ ^ 2) - ⟪x, n⟫ ^ 2 * ⟪u, u⟫ -
      ⟪x, u⟫ ^ 2 * ⟪n, n⟫ + 2 * ⟪x, n⟫ * ⟪x, u⟫ * ⟪n, u⟫ := by
    simp only [inner_V3, cross_def]; simp; ring
  rw [key, hn, hu, hnu]; ring

theorem exists_others (i : Fin 3) : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
  revert i; decide

namespace RigidBody

variable (B : RigidBody) {g μ : ℝ}

theorem resp_d : B.resp B.d = (1 / B.mass) • B.d := by
  have h : B.d ×₃ B.d = 0 := by
    ext i; fin_cases i <;> simp [cross_def] <;> ring
  have h0 : (0 : V3) ×₃ B.d = 0 := by simp [cross]
  rw [resp_apply, h, map_zero, h0, add_zero]

/-- Three orthonormal eigenvectors of the response, with increasing eigenvalues. -/
structure Axes (u₁ u₂ u₃ : V3) (l₂ : ℝ) : Prop where
  h11 : ⟪u₁, u₁⟫ = 1
  h22 : ⟪u₂, u₂⟫ = 1
  h33 : ⟪u₃, u₃⟫ = 1
  h12 : ⟪u₁, u₂⟫ = 0
  h13 : ⟪u₁, u₃⟫ = 0
  h23 : ⟪u₂, u₃⟫ = 0
  expand : ∀ x : V3, x = ⟪u₁, x⟫ • u₁ + ⟪u₂, x⟫ • u₂ + ⟪u₃, x⟫ • u₃
  e1 : B.resp u₁ = (1 / B.mass) • u₁
  e2 : B.resp u₂ = l₂ • u₂
  e3 : B.resp u₃ = ‖B.resp‖ • u₃
  lt : 1 / B.mass < l₂
  le : l₂ ≤ ‖B.resp‖
  side : 0 < ⟪u₁, B.d⟫

theorem exists_axes : ∃ u₁ u₂ u₃ l₂, B.Axes u₁ u₂ u₃ l₂ := by
  have hsym : (B.resp : V3 →ₗ[ℝ] V3).IsSymmetric := fun a b ↦ B.resp_symm a b
  have h3 : Module.finrank ℝ V3 = 3 := by simp
  obtain ⟨b, hb⟩ : ∃ b, b = hsym.eigenvectorBasis h3 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = hsym.eigenvalues h3 := ⟨_, rfl⟩
  have he (i) : B.resp (b i) = l i • b i := by
    rw [hb, hl]; exact hsym.apply_eigenvectorBasis h3 i
  have hbb (i j) : ⟪b i, b j⟫ = if i = j then 1 else 0 := b.inner_eq_ite i j
  have hm := one_div_pos.2 B.mass_pos
  have hd2 : 0 < ⟪B.d, B.d⟫ := real_inner_self_pos.2 B.d_ne
  -- the eigenvalue is `1 / m` only for vectors parallel to `d`
  have hli (i) : l i = 1 / B.mass + ⟪B.J.symm (B.d ×₃ b i), B.d ×₃ b i⟫ := by
    have h := B.inner_resp (b i) (b i)
    rw [he, real_inner_smul_left, hbb] at h
    simpa using h
  have hge (i) (h : ⟪b i, B.d⟫ ^ 2 < ⟪B.d, B.d⟫) : 1 / B.mass < l i := by
    have h1 : B.d ×₃ b i ≠ 0 := by
      intro h0
      have h2 := inner_cross_cross B.d (b i)
      rw [h0, inner_zero_left, hbb, ite_eq_left rfl, real_inner_comm (b i) B.d] at h2
      linarith
    rw [hli]
    linarith [B.J_symm_pos h1]
  have hdi (i) : l i * ⟪b i, B.d⟫ = 1 / B.mass * ⟪b i, B.d⟫ := by
    have h1 := B.resp_symm (b i) B.d
    rwa [he, resp_d, real_inner_smul_left, real_inner_smul_right] at h1
  have hsum (x : V3) : x = ∑ i, ⟪b i, x⟫ • b i := (b.sum_repr' x).symm
  obtain ⟨i, hi⟩ : ∃ i, ⟪b i, B.d⟫ ≠ 0 := by
    by_contra! h
    exact B.d_ne (by rw [hsum B.d]; simp [h])
  have hli1 : l i = 1 / B.mass := mul_right_cancel₀ hi (hdi i)
  have hpar : ⟪B.d, B.d⟫ = ⟪b i, B.d⟫ ^ 2 := by
    have h1 : ⟪b i, B.d⟫ ^ 2 ≤ ⟪B.d, B.d⟫ := by
      have := real_inner_mul_inner_self_le (b i) B.d
      rw [hbb] at this; simp at this
      rw [real_inner_self_eq_norm_sq]; linarith
    by_contra h
    exact (hge i (lt_of_le_of_ne h1 (Ne.symm h))).ne' hli1
  obtain ⟨j, k, hij, hik, hjk, huniv, hljk⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (Finset.univ : Finset (Fin 3)) = {i, j, k} ∧ l j ≤ l k := by
    obtain ⟨j, k, h1, h2, h3, h4⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (Finset.univ : Finset (Fin 3)) = {i, j, k} :=
      exists_others i
    rcases le_total (l j) (l k) with h | h
    · exact ⟨j, k, h1, h2, h3, h4, h⟩
    · exact ⟨k, j, h2, h1, h3.symm, by rw [h4]; congr 1; exact Finset.pair_comm _ _, h⟩
  have hsum3 (x : V3) : x = ⟪b i, x⟫ • b i + ⟪b j, x⟫ • b j + ⟪b k, x⟫ • b k := by
    conv_lhs => rw [hsum x]
    rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton, add_assoc]
  have hlt (r) (hr : i ≠ r) : 1 / B.mass < l r := by
    refine hge r ?_
    have h1 : ⟪b r, B.d⟫ = 0 := by
      have h2 : B.d = ⟪b i, B.d⟫ • b i := by
        rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hbb,
          real_inner_comm (b i) B.d, hpar]
        simp; ring
      rw [h2, real_inner_smul_right, hbb, ite_eq_right hr.symm, mul_zero]
    rw [h1]; simpa using hd2
  -- the largest eigenvalue is the norm
  have hk0 : 0 < l k := hm.trans (hlt k hik)
  have hnorm : ‖B.resp‖ = l k := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hk0.le fun x ↦ ?_) ?_
    · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h1 : B.resp x = (l i * ⟪b i, x⟫) • b i + (l j * ⟪b j, x⟫) • b j + (l k * ⟪b k, x⟫) • b k := by
        conv_lhs => rw [hsum3 x]
        simp only [map_add, map_smul, he, smul_smul]
        simp only [mul_comm]
      have h2 (p q r : ℝ) : ‖p • b i + q • b j + r • b k‖ ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hbb,
          hij, hik, hjk, hij.symm, hik.symm, hjk.symm, ite_true, ite_false]
        ring
      rw [h1, h2]
      conv_rhs => rw [mul_pow, hsum3 x, h2]
      simp only [mul_pow]
      have h3 : l i ^ 2 ≤ l k ^ 2 := by rw [hli1]; gcongr; exact (hlt k hik).le
      have h4 : l j ^ 2 ≤ l k ^ 2 := by
        have := hm.trans (hlt j hij); gcongr
      linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ⟪b i, x⟫),
        mul_le_mul_of_nonneg_right h4 (sq_nonneg ⟪b j, x⟫)]
    · have h1 := B.resp.le_opNorm (b k)
      rwa [he, norm_smul, b.norm_eq_one, mul_one, mul_one, norm_eq_abs, abs_of_pos hk0] at h1
  -- orient the first axis
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < s * ⟪b i, B.d⟫ := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  refine ⟨s • b i, b j, b k, l j, ?_, by simp, by simp, ?_, ?_, by simp [hbb, hjk],
    fun x ↦ ?_, ?_, he j, by rw [hnorm, he], hlt j hij, by rw [hnorm]; exact hljk, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, hbb, ite_eq_left rfl, mul_one, hs]
  · rw [real_inner_smul_left, hbb, ite_eq_right hij, mul_zero]
  · rw [real_inner_smul_left, hbb, ite_eq_right hik, mul_zero]
  · conv_lhs => rw [hsum3 x]
    rw [real_inner_smul_left, smul_smul, show s * ⟪b i, x⟫ * s = ⟪b i, x⟫ by linear_combination ⟪b i, x⟫ * hs]
  · rw [map_smul, he, hli1, smul_comm]
  · rwa [real_inner_smul_left]

/-- Smallest friction coefficient with the paradox: `2 √(λ₁ λ₃) / (λ₃ - λ₁)` for the smallest
eigenvalue `λ₁ = 1 / m` and the largest eigenvalue `λ₃` of the response. -/
noncomputable def μMin : ℝ := 2 * √(1 / B.mass * ‖B.resp‖) / (‖B.resp‖ - 1 / B.mass)

theorem lt_norm_resp : 1 / B.mass < ‖B.resp‖ := by
  obtain ⟨u₁, u₂, u₃, l₂, h⟩ := B.exists_axes
  exact h.lt.trans_le h.le

theorem μMin_pos : 0 < B.μMin := by
  have h1 := one_div_pos.2 B.mass_pos
  have h2 := B.lt_norm_resp
  have h3 := h1.trans h2
  exact div_pos (by positivity) (by linarith)

/-- Tangential velocity of `P` caused by a unit normal impulse. -/
noncomputable def side (n : V3) : V3 := B.resp n - ⟪n, B.resp n⟫ • n

variable {B} {n v : V3}

theorem inner_side (hn : ⟪n, n⟫ = 1) : ⟪n, B.side n⟫ = 0 := by
  rw [side, inner_sub_right, real_inner_smul_right, hn]; ring

theorem side_sq (hn : ⟪n, n⟫ = 1) : ‖B.side n‖ ^ 2 = ⟪B.resp n, B.resp n⟫ - ⟪n, B.resp n⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, side]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hn,
    real_inner_comm n (B.resp n)]
  ring

/-- The angle between `n` and `resp n` is bounded. -/
theorem side_le (hn : ⟪n, n⟫ = 1) : B.μMin * ‖B.side n‖ ≤ ⟪n, B.resp n⟫ := by
  obtain ⟨u₁, u₂, u₃, l₂, h⟩ := B.exists_axes
  have hm := one_div_pos.2 B.mass_pos
  obtain ⟨l₁, hl₁⟩ : ∃ l, l = 1 / B.mass := ⟨_, rfl⟩
  obtain ⟨l₃, hl₃⟩ : ∃ l, l = ‖B.resp‖ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪n, B.resp n⟫ := ⟨_, rfl⟩
  have h1 := h.lt; have h2 := h.le
  rw [← hl₁] at hm h1
  rw [← hl₃] at h2
  have ha0 : 0 < a := by
    have := B.resp_pos n
    rw [hn, ← hl₁, real_inner_comm, ← ha] at this; linarith
  obtain ⟨x, hx⟩ : ∃ x, x = ⟪u₁, n⟫ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ⟪u₂, n⟫ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪u₃, n⟫ := ⟨_, rfl⟩
  have hnn : n = x • u₁ + y • u₂ + z • u₃ := by rw [hx, hy, hz]; exact h.expand n
  have hr : B.resp n = (l₁ * x) • u₁ + (l₂ * y) • u₂ + (l₃ * z) • u₃ := by
    rw [hnn]; simp only [map_add, map_smul, h.e1, h.e2, h.e3, ← hl₁, ← hl₃, smul_smul, mul_comm]
  have h21 : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm, h.h12]
  have h31 : ⟪u₃, u₁⟫ = 0 := by rw [real_inner_comm, h.h13]
  have h32 : ⟪u₃, u₂⟫ = 0 := by rw [real_inner_comm, h.h23]
  have e0 : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    rw [← hn]; conv_rhs => rw [hnn]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.h11,
      h.h22, h.h33, h.h12, h.h13, h.h23, h21, h31, h32]; ring
  have e1 : a = l₁ * x ^ 2 + l₂ * y ^ 2 + l₃ * z ^ 2 := by
    rw [ha, hr]; nth_rw 1 [hnn]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.h11,
      h.h22, h.h33, h.h12, h.h13, h.h23, h21, h31, h32]; ring
  have e2 : ⟪B.resp n, B.resp n⟫ = l₁ ^ 2 * x ^ 2 + l₂ ^ 2 * y ^ 2 + l₃ ^ 2 * z ^ 2 := by
    rw [hr]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.h11,
      h.h22, h.h33, h.h12, h.h13, h.h23, h21, h31, h32]; ring
  have h3 : ‖B.side n‖ ^ 2 ≤ (l₁ + l₃) * a - l₁ * l₃ - a ^ 2 := by
    rw [side_sq hn, e2, ← ha]
    have h4 : 0 ≤ (l₂ - l₁) * (l₃ - l₂) * y ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg y)
    have h5 : (l₁ + l₃) * a - l₁ * l₃ - a ^ 2 - (l₁ ^ 2 * x ^ 2 + l₂ ^ 2 * y ^ 2 + l₃ ^ 2 * z ^ 2 -
        a ^ 2) = (l₂ - l₁) * (l₃ - l₂) * y ^ 2 := by
      rw [e1]; linear_combination (l₁ * l₃) * e0
    linarith
  have hd : 0 < l₃ - l₁ := by linarith
  have h13 : 0 < l₁ * l₃ := mul_pos hm (by linarith)
  rw [μMin, ← hl₁, ← hl₃, ← ha, div_mul_eq_mul_div, div_le_iff₀ hd]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h6 : (2 * √(l₁ * l₃) * ‖B.side n‖) ^ 2 = 4 * (l₁ * l₃) * ‖B.side n‖ ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt h13.le]; ring
  rw [h6]
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * (l₁ * l₃) by linarith)
  linarith [sq_nonneg ((l₁ + l₃) * a - 2 * (l₁ * l₃))]

/-- **Below `μMin` there is no paradox**, uniformly in orientation and sliding direction. -/
theorem slipCoeff_lower_bound (hn : ⟪n, n⟫ = 1) (hnv : ⟪n, v⟫ = 0) (hμ : 0 ≤ μ) (hμ' : μ ≤ B.μMin) :
    (1 - μ / B.μMin) / B.mass ≤ B.slipCoeff μ n v := by
  have h0 := B.μMin_pos
  have h1 := side_le (B := B) hn
  have h2 : ⟪v, B.resp n⟫ / ‖v‖ ≤ ‖B.side n‖ := by
    have h3 : ⟪v, B.resp n⟫ = ⟪v, B.side n⟫ := by
      rw [side, inner_sub_right, real_inner_smul_right, real_inner_comm n v, hnv]; ring
    rw [h3]
    exact div_le_of_le_mul₀ (norm_nonneg v) (norm_nonneg _) (by
      rw [mul_comm]; exact real_inner_le_norm v _)
  have h4 := B.resp_pos n
  rw [hn, mul_one, real_inner_comm] at h4
  have h5 : μ * ‖B.side n‖ ≤ μ / B.μMin * ⟪n, B.resp n⟫ := by
    have := mul_le_mul_of_nonneg_left h1 (div_nonneg hμ h0.le)
    calc μ * ‖B.side n‖ = μ / B.μMin * (B.μMin * ‖B.side n‖) := by field_simp
      _ ≤ _ := this
  have h6 : 0 ≤ 1 - μ / B.μMin := sub_nonneg.2 ((div_le_one h0).2 hμ')
  have h7 := mul_le_mul_of_nonneg_left h4 h6
  have h8 := mul_le_mul_of_nonneg_left h2 hμ
  rw [slipCoeff_eq, div_eq_mul_one_div]
  linarith

end RigidBody

end LeanPainleve
