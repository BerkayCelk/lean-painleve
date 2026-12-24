import LeanPainleve.SpatialMechanism
import LeanPainleve.ContactStep

/-!
# Impacts of planar mechanisms

The impulsive form of the contact laws for a planar mechanism. An impulse always exists, it does not
increase the kinetic energy, and it is unique if `P` approaches the floor. During slip along the floor
an impulse without collision exists if and only if `slipCoeff ≤ 0`; it stops the contact point.
Afterwards a consistent contact exists. So every paradoxical state can be left by an impact.
-/

namespace LeanPainleve

open Real
open scoped RealInnerProductSpace

namespace SpatialMechanism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An impact at the shape `φ` with impulse `(Λt, Λn)` changes the shape velocity `w` to `w'` and the
velocity `(v, y)` of `P` to `(v', y')`. Coulomb's law holds for the impulse and the velocity after the
impact, and the impact is inelastic. -/
structure Impact (M : SpatialMechanism E ℝ) (μ : ℝ) (φ w : E) (v y : ℝ) (Λt Λn : ℝ) (w' : E)
    (v' y' : ℝ) : Prop where
  tangential : M.mass * (v' - v + fderiv ℝ M.X φ (w' - w)) = Λt
  normal : M.mass * (y' - y + fderiv ℝ M.Y φ (w' - w)) = Λn
  shape : ∀ e, M.K φ (w' - w) e = -(Λt * fderiv ℝ M.X φ e + Λn * fderiv ℝ M.Y φ e)
  impulse_nonneg : 0 ≤ Λn
  velocity_nonneg : 0 ≤ y'
  complementarity : Λn * y' = 0
  cone : |Λt| ≤ μ * Λn
  slides_left : v' < 0 → Λt = μ * Λn
  slides_right : 0 < v' → Λt = -(μ * Λn)

/-- Consistent contact while `P` is at rest: Coulomb's law with the tangential acceleration. -/
structure RestContact (M : SpatialMechanism E ℝ) (g μ : ℝ) (φ w a : E) (aₜ aₙ N F : ℝ) : Prop
    extends M.Dynamics g φ w a aₜ aₙ N F where
  normal_nonneg : 0 ≤ N
  accel_nonneg : 0 ≤ aₙ
  complementarity : N * aₙ = 0
  cone : |F| ≤ μ * N
  slides_left : aₜ < 0 → F = μ * N
  slides_right : 0 < aₜ → F = -(μ * N)

/-- Two times the kinetic energy if `P` has the velocity `(v, y)`. -/
noncomputable def kinetic (M : SpatialMechanism E ℝ) (φ w : E) (v y : ℝ) : ℝ :=
  M.mass * ((v + fderiv ℝ M.X φ w) ^ 2 + (y + fderiv ℝ M.Y φ w) ^ 2) + M.K φ w w

/-- Tangential velocity of `P` per unit of tangential impulse. -/
noncomputable def respT (M : SpatialMechanism E ℝ) (φ : E) : ℝ :=
  1 / M.mass + fderiv ℝ M.X φ (M.solve φ (fderiv ℝ M.X φ))

/-- Tangential velocity of `P` per unit of normal impulse. -/
noncomputable def respTN (M : SpatialMechanism E ℝ) (φ : E) : ℝ :=
  fderiv ℝ M.X φ (M.solve φ (fderiv ℝ M.Y φ))

/-- Normal velocity of `P` per unit of normal impulse. -/
noncomputable def respN (M : SpatialMechanism E ℝ) (φ : E) : ℝ :=
  1 / M.mass + fderiv ℝ M.Y φ (M.solve φ (fderiv ℝ M.Y φ))

variable [FiniteDimensional ℝ E] {M : SpatialMechanism E ℝ} {g μ : ℝ} {φ w w' : E}
  {v y v' y' Λt Λn : ℝ}

theorem solve_nonneg (hφ : φ ∈ M.dom) (f : E →L[ℝ] ℝ) : 0 ≤ f (M.solve φ f) := by
  rcases eq_or_ne (M.solve φ f) 0 with h | h
  · rw [h, map_zero]
  · have := M.K_pos φ hφ _ h
    rw [K_solve hφ] at this
    exact this.le

theorem respN_pos (hφ : φ ∈ M.dom) : 0 < M.respN φ :=
  add_pos_of_pos_of_nonneg (one_div_pos.2 M.mass_pos) (solve_nonneg hφ _)

theorem respT_pos (hφ : φ ∈ M.dom) : 0 < M.respT φ :=
  add_pos_of_pos_of_nonneg (one_div_pos.2 M.mass_pos) (solve_nonneg hφ _)

/-- The response matrix is positive definite. -/
theorem resp_det (hφ : φ ∈ M.dom) : M.respTN φ ^ 2 < M.respT φ * M.respN φ := by
  obtain ⟨a, ha⟩ : ∃ a, a = fderiv ℝ M.X φ (M.solve φ (fderiv ℝ M.X φ)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = fderiv ℝ M.X φ (M.solve φ (fderiv ℝ M.Y φ)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = fderiv ℝ M.Y φ (M.solve φ (fderiv ℝ M.Y φ)) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact solve_nonneg hφ _
  have hc0 : 0 ≤ c := by rw [hc]; exact solve_nonneg hφ _
  have key (s : ℝ) : 0 ≤ a * (s * s) + (2 * b) * s + c := by
    have h1 := solve_nonneg hφ (s • fderiv ℝ M.X φ + fderiv ℝ M.Y φ)
    have h2 := apply_solve hφ (fderiv ℝ M.Y φ) (fderiv ℝ M.X φ)
    rw [solve_add, solve_smul] at h1
    simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul] at h1
    rw [h2, ← ha, ← hb, ← hc] at h1
    linarith
  have h3 := discrim_le_zero key
  rw [discrim] at h3
  have hm := one_div_pos.2 M.mass_pos
  rw [respT, respN, respTN, ← ha, ← hb, ← hc]
  nlinarith [mul_nonneg hm.le ha0, mul_nonneg hm.le hc0, mul_pos hm hm]

/-- `slipCoeff` in terms of the response matrix, for slip in the negative direction. -/
theorem slipCoeff_of_neg (hφ : φ ∈ M.dom) (hv : v < 0) :
    M.slipCoeff μ φ v = M.respN φ + μ * M.respTN φ := by
  have h0 := hv.ne
  rw [slipCoeff_eq hφ, coupling, respN, respTN, norm_eq_abs, abs_of_neg hv]
  simp
  field_simp
  ring

/-- An impact is a step of the contact point, together with the change of the shape velocity. -/
theorem impact_iff (hφ : φ ∈ M.dom) : M.Impact μ φ w v y Λt Λn w' v' y' ↔
    w' = w - M.solve φ (Λt • fderiv ℝ M.X φ + Λn • fderiv ℝ M.Y φ) ∧
      ContactStep (M.respT φ) (M.respTN φ) (M.respN φ) μ v y Λt Λn v' y' := by
  have hm := M.mass_pos.ne'
  have hsym := apply_solve hφ (fderiv ℝ M.Y φ) (fderiv ℝ M.X φ)
  have e1 : fderiv ℝ M.X φ (M.solve φ (Λt • fderiv ℝ M.X φ + Λn • fderiv ℝ M.Y φ)) =
      Λt * (M.respT φ - 1 / M.mass) + Λn * M.respTN φ := by
    rw [solve_add, solve_smul, solve_smul, map_add, map_smul, map_smul, respT, respTN]
    simp only [smul_eq_mul]; ring
  have e2 : fderiv ℝ M.Y φ (M.solve φ (Λt • fderiv ℝ M.X φ + Λn • fderiv ℝ M.Y φ)) =
      Λt * M.respTN φ + Λn * (M.respN φ - 1 / M.mass) := by
    rw [solve_add, solve_smul, solve_smul, map_add, map_smul, map_smul, respN, respTN, hsym]
    simp only [smul_eq_mul]; ring
  constructor
  · intro h
    have hw : w' - w = -M.solve φ (Λt • fderiv ℝ M.X φ + Λn • fderiv ℝ M.Y φ) := by
      apply K_injective hφ
      ext e
      rw [h.shape e, map_neg, neg_apply, K_solve hφ]
      simp
    have h1 := h.tangential
    have h2 := h.normal
    rw [hw, map_neg, e1] at h1
    rw [hw, map_neg, e2] at h2
    refine ⟨by rw [sub_eq_add_neg, ← hw]; abel, ⟨?_, ?_, h.impulse_nonneg, h.velocity_nonneg,
      h.complementarity, h.cone, h.slides_left, h.slides_right⟩⟩
    · field_simp at h1; apply mul_left_cancel₀ hm; linarith
    · field_simp at h2; apply mul_left_cancel₀ hm; linarith
  · rintro ⟨hw, h⟩
    have hw' : w' - w = -M.solve φ (Λt • fderiv ℝ M.X φ + Λn • fderiv ℝ M.Y φ) := by
      rw [hw]; abel
    refine ⟨?_, ?_, fun e ↦ ?_, h.impulse_nonneg, h.velocity_nonneg, h.complementarity, h.cone,
      h.slides_left, h.slides_right⟩
    · rw [hw', map_neg, e1, h.tangential]; field_simp; ring
    · rw [hw', map_neg, e2, h.normal]; field_simp; ring
    · rw [hw', map_neg, neg_apply, K_solve hφ]; simp

/-- **An impact always exists.** -/
theorem exists_impact (hφ : φ ∈ M.dom) (hμ : 0 ≤ μ) (w : E) (v y : ℝ) :
    ∃ Λt Λn w' v' y', M.Impact μ φ w v y Λt Λn w' v' y' := by
  obtain ⟨Λt, Λn, v', y', h⟩ := exists_contactStep (respN_pos hφ) (resp_det hφ) hμ v y
  exact ⟨Λt, Λn, _, v', y', (impact_iff hφ).2 ⟨rfl, h⟩⟩

/-- The impact is unique if `P` approaches the floor. -/
theorem Impact.unique (hφ : φ ∈ M.dom) (hμ : 0 ≤ μ) (hy : y < 0) {Λt₁ Λn₁ v₁ y₁ : ℝ} {w₁ : E}
    (h : M.Impact μ φ w v y Λt Λn w' v' y') (h₁ : M.Impact μ φ w v y Λt₁ Λn₁ w₁ v₁ y₁) :
    Λt₁ = Λt ∧ Λn₁ = Λn ∧ w₁ = w' ∧ v₁ = v' ∧ y₁ = y' := by
  obtain ⟨h1, h2⟩ := (impact_iff hφ).1 h
  obtain ⟨h3, h4⟩ := (impact_iff hφ).1 h₁
  obtain ⟨h5, h6, h7, h8⟩ := h2.unique h4 (resp_det hφ) hμ hy
  exact ⟨h5, h6, by rw [h3, h1, h5, h6], h7, h8⟩

omit [FiniteDimensional ℝ E] in
/-- **An impact does not increase the kinetic energy.** -/
theorem Impact.kinetic_le (hφ : φ ∈ M.dom) (h : M.Impact μ φ w v y Λt Λn w' v' y') :
    M.kinetic φ w' v' y' ≤ M.kinetic φ w v y := by
  obtain ⟨d, hd⟩ : ∃ d, d = w' - w := ⟨_, rfl⟩
  have hw : w = w' - d := by rw [hd]; abel
  have h1 := h.tangential
  have h2 := h.normal
  have h3 := h.shape w'
  rw [← hd] at h1 h2 h3
  have h4 : 0 ≤ M.K φ d d := by
    rcases eq_or_ne d 0 with h0 | h0
    · simp [h0]
    · exact (M.K_pos φ hφ d h0).le
  have h5 : Λt * v' ≤ 0 := by
    have h6 := h.impulse_nonneg
    have h7 : 0 ≤ μ * Λn := (abs_nonneg _).trans h.cone
    obtain hu | hu | hu := lt_trichotomy v' 0
    · rw [h.slides_left hu]; exact mul_nonpos_of_nonneg_of_nonpos h7 hu.le
    · rw [hu, mul_zero]
    · rw [h.slides_right hu]; linarith [mul_nonneg h7 hu.le]
  have h6 := h.complementarity
  have hsym := M.K_symm φ w' d
  have hm := M.mass_pos
  rw [kinetic, kinetic, hw]
  simp only [map_sub, sub_apply]
  obtain ⟨P, hP⟩ : ∃ P, P = v' - v + fderiv ℝ M.X φ d := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = y' - y + fderiv ℝ M.Y φ d := ⟨_, rfl⟩
  have e1 : v + (fderiv ℝ M.X φ w' - fderiv ℝ M.X φ d) = v' + fderiv ℝ M.X φ w' - P := by
    rw [hP]; ring
  have e2 : y + (fderiv ℝ M.Y φ w' - fderiv ℝ M.Y φ d) = y' + fderiv ℝ M.Y φ w' - R := by
    rw [hR]; ring
  rw [← hP] at h1
  rw [← hR] at h2
  rw [e1, e2, hsym, h3]
  have h7 : 0 ≤ M.mass * (P ^ 2 + R ^ 2) := by positivity
  have h8 : M.mass * ((v' + fderiv ℝ M.X φ w' - P) ^ 2 + (y' + fderiv ℝ M.Y φ w' - R) ^ 2) =
      M.mass * ((v' + fderiv ℝ M.X φ w') ^ 2 + (y' + fderiv ℝ M.Y φ w') ^ 2) +
        M.mass * (P ^ 2 + R ^ 2) - 2 * (Λt * (v' + fderiv ℝ M.X φ w')) -
          2 * (Λn * (y' + fderiv ℝ M.Y φ w')) := by
    rw [← h1, ← h2]; ring
  rw [h8]
  linarith

/-- For `slipCoeff ≤ 0` an impulse without collision stops the contact point. -/
theorem exists_stop_impact (hφ : φ ∈ M.dom) (hμ : 0 ≤ μ) (hv : v < 0)
    (hp : M.slipCoeff μ φ v ≤ 0) (w : E) :
    ∃ Λt Λn w', 0 < Λn ∧ M.Impact μ φ w v 0 Λt Λn w' 0 0 := by
  have hD := resp_det hφ
  have hC := respN_pos hφ
  rw [slipCoeff_of_neg hφ hv] at hp
  obtain ⟨A, hA'⟩ : ∃ A, A = M.respT φ := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = M.respTN φ := ⟨_, rfl⟩
  obtain ⟨C, hC'⟩ : ∃ C, C = M.respN φ := ⟨_, rfl⟩
  rw [← hB', ← hC'] at hp
  rw [← hA', ← hB', ← hC'] at hD
  rw [← hC'] at hC
  have hB : B < 0 := by
    by_contra! hB
    linarith [mul_nonneg hμ hB]
  have hd : 0 < A * C - B ^ 2 := by linarith
  have hn : 0 < B * v / (A * C - B ^ 2) := div_pos (mul_pos_of_neg_of_neg hB hv) hd
  refine ⟨-(C * v) / (A * C - B ^ 2), B * v / (A * C - B ^ 2), _, hn,
    (impact_iff hφ).2 ⟨rfl, ?_⟩⟩
  rw [← hA', ← hB', ← hC']
  refine ⟨by field_simp; ring, by field_simp; ring, hn.le, le_rfl, mul_zero _, ?_,
    fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  have h1 : 0 < -(C * v) := neg_pos.2 (mul_neg_of_pos_of_neg hC hv)
  rw [abs_of_pos (div_pos h1 hd), ← mul_div_assoc]
  gcongr
  linarith [mul_nonneg_of_nonpos_of_nonpos hp hv.le]

/-- **Impact without collision.** While `P` slides along the floor in the negative direction, a
nonzero impulse is possible if and only if `slipCoeff ≤ 0`. -/
theorem exists_impact_without_collision_iff (hφ : φ ∈ M.dom) (hμ : 0 ≤ μ) (hv : v < 0) (w : E) :
    (∃ Λt Λn w' v' y', 0 < Λn ∧ M.Impact μ φ w v 0 Λt Λn w' v' y') ↔ M.slipCoeff μ φ v ≤ 0 := by
  have hD := resp_det hφ
  have hC := respN_pos hφ
  have hA := respT_pos hφ
  rw [slipCoeff_of_neg hφ hv]
  obtain ⟨A, hA'⟩ : ∃ A, A = M.respT φ := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = M.respTN φ := ⟨_, rfl⟩
  obtain ⟨C, hC'⟩ : ∃ C, C = M.respN φ := ⟨_, rfl⟩
  constructor
  · rintro ⟨Λt, Λn, w', v', y', hn, h⟩
    have h := ((impact_iff hφ).1 h).2
    rw [← hA', ← hB', ← hC'] at hD h
    rw [← hC'] at hC
    rw [← hB', ← hC']
    have hy : y' = 0 := (mul_eq_zero.1 h.complementarity).resolve_left hn.ne'
    have h1 := h.normal
    have h2 := h.tangential
    rw [hy, zero_add] at h1
    have h3 : Λn * (A * C - B ^ 2) = B * (v - v') := by
      rw [h2]; linear_combination -A * h1
    have h4 : 0 < Λn * (A * C - B ^ 2) := mul_pos hn (by linarith)
    obtain hu | hu | hu := lt_trichotomy v' 0
    · rw [h.slides_left hu] at h1
      have h5 : Λn * (C + μ * B) = 0 := by linarith
      exact ((mul_eq_zero.1 h5).resolve_left hn.ne').le
    · rw [hu, sub_zero] at h3
      have hB : B < 0 := by
        by_contra! hB
        linarith [mul_nonpos_of_nonneg_of_nonpos hB hv.le]
      have h5 := (abs_le.1 h.cone).2
      have h6 := mul_le_mul_of_nonneg_left h5 (neg_nonneg.2 hB.le)
      have h7 : Λn * (C + μ * B) ≤ 0 := by linarith
      by_contra! h8
      linarith [mul_pos hn h8]
    · rw [h.slides_right hu] at h1
      have hB : B < 0 := by
        rw [h3] at h4
        by_contra! hB
        linarith [mul_nonpos_of_nonneg_of_nonpos hB (show v - v' ≤ 0 by linarith)]
      have h5 : 0 < Λn * (C - μ * B) :=
        mul_pos hn (by linarith [mul_nonneg hμ (neg_nonneg.2 hB.le)])
      linarith
  · intro hp
    rw [← slipCoeff_of_neg hφ hv] at hp
    obtain ⟨Λt, Λn, w', hn, h⟩ := exists_stop_impact hφ hμ hv hp w
    exact ⟨Λt, Λn, w', 0, 0, hn, h⟩

/-- **After the impact a consistent contact exists.** -/
theorem exists_restContact (hφ : φ ∈ M.dom) (hμ : 0 ≤ μ) (g : ℝ) (w : E) :
    ∃ a aₜ aₙ N F, M.RestContact g μ φ w a aₜ aₙ N F := by
  obtain ⟨F, N, aₜ, aₙ, h⟩ := exists_contactStep (respN_pos hφ) (resp_det hφ) hμ
    (-fderiv ℝ M.X φ (M.solve φ (M.free φ w)) - fderiv ℝ (fderiv ℝ M.X) φ w w)
    (M.slipLoad g φ w)
  have hm := M.mass_pos.ne'
  have hsym := apply_solve hφ (fderiv ℝ M.Y φ) (fderiv ℝ M.X φ)
  refine ⟨M.solve φ (M.free φ w - (F • fderiv ℝ M.X φ + N • fderiv ℝ M.Y φ)), aₜ, aₙ, N, F,
    ⟨?_, ?_, fun e ↦ ?_⟩, h.impulse_nonneg, h.velocity_nonneg, h.complementarity, h.cone,
    h.slides_left, h.slides_right⟩
  · rw [h.tangential, respT, respTN, solve_sub, solve_add, solve_smul, solve_smul]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    field_simp; ring
  · rw [h.normal, respN, respTN, slipLoad, solve_sub, solve_add, solve_smul, solve_smul]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    rw [hsym]
    field_simp; ring
  · rw [K_solve hφ]
    simp only [sub_apply, add_apply, smul_apply, free_apply, smul_eq_mul]
    have h1 : ⟪F, fderiv ℝ M.X φ e⟫ = F * fderiv ℝ M.X φ e := by simp [mul_comm]
    rw [h1]
    ring

/-- **Every paradoxical state can be left by an impact.** No consistent slip exists, but an impulse
brings `P` to rest without increasing the kinetic energy, and then a consistent contact exists. -/
theorem paradox_continuation (hφ : φ ∈ M.dom) (hμ : 0 ≤ μ) (hv : v < 0)
    (hp : M.slipCoeff μ φ v ≤ 0) (hb : M.slipLoad g φ w < 0) :
    (¬ ∃ a aₜ aₙ N F, M.SlipContact g μ φ w v a aₜ aₙ N F) ∧
      ∃ Λt Λn w', 0 < Λn ∧ M.Impact μ φ w v 0 Λt Λn w' 0 0 ∧
        M.kinetic φ w' 0 0 ≤ M.kinetic φ w v 0 ∧
        ∃ a aₜ aₙ N F, M.RestContact g μ φ w' a aₜ aₙ N F := by
  refine ⟨?_, ?_⟩
  · rw [exists_slipContact_iff hφ]
    rintro (h | h) <;> linarith
  · obtain ⟨Λt, Λn, w', hn, h⟩ := exists_stop_impact hφ hμ hv hp w
    exact ⟨Λt, Λn, w', hn, h, h.kinetic_le hφ, exists_restContact hφ hμ g w'⟩

end SpatialMechanism

end LeanPainleve
