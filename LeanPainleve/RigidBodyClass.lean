import LeanPainleve.RigidBodyOnset
import LeanPainleve.Threshold

/-!
# Rigid bodies in space: bounded force below `μMin`, and which bodies only attract

* Below `μMin` the normal force of every slip motion stays bounded. With `exists_diverging` this makes
  `μMin` the exact threshold for a diverging force, for every rigid body in space.
* `forall_turnRate_nonneg_iff`: for every `μ > μMin`, the contact force never turns the sliding
  direction away from the paradox if and only if the response is the same in all directions
  perpendicular to `d`, as for a rod or a body with rotational symmetry about `d`.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

theorem norm_cross_le (a b : V3) : ‖a ×₃ b‖ ≤ ‖a‖ * ‖b‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h := inner_cross_cross a b
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [h, mul_pow]
  linarith [sq_nonneg ⟪a, b⟫]

namespace RigidBody

variable {B : RigidBody} {g μ : ℝ}

/-! ### Energy -/

/-- Two times the energy. -/
noncomputable def energy (B : RigidBody) (g : ℝ) (n ω v : V3) : ℝ :=
  B.mass * ⟪v + ω ×₃ B.d, v + ω ×₃ B.d⟫ + ⟪B.J ω, ω⟫ + 2 * (B.mass * g * ⟪n, B.d⟫)

variable {n ω v : ℝ → V3} {N : ℝ → ℝ} {t₀ T t : ℝ}

/-- During slip the energy changes by the power of the friction force only. -/
theorem SlipMotion.hasDerivAt_energy (h : B.SlipMotion g μ n ω v N t₀ T) (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun t ↦ B.energy g (n t) (ω t) (v t)) (-(2 * (μ * N t * ‖v t‖))) t := by
  obtain ⟨α, A, hω, hv, hc, -⟩ := h.contact t ht
  have hV : HasDerivAt (fun t ↦ v t + ω t ×₃ B.d) (A + v t ×₃ ω t + α ×₃ B.d) t := by
    refine hv.fun_add ?_
    have := (LinearMap.toContinuousLinearMap (crossLin.flip B.d)).hasFDerivAt.comp_hasDerivAt t hω
    exact this
  have hJ : HasDerivAt (fun t ↦ B.J (ω t)) (B.J α) t :=
    (B.J : V3 →L[ℝ] V3).hasFDerivAt.comp_hasDerivAt t hω
  refine (((hV.inner ℝ hV).const_mul B.mass).fun_add (hJ.inner ℝ hω) |>.fun_add
    ((((h.normal t ht).inner ℝ (hasDerivAt_const t B.d)).const_mul (B.mass * g)).const_mul
      2)).congr_deriv ?_
  obtain ⟨V, hVd⟩ : ∃ V, V = v t + ω t ×₃ B.d := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = slipForce μ (N t) (n t) (v t) := ⟨_, rfl⟩
  have e1 : B.mass * ⟪V, A + v t ×₃ ω t + α ×₃ B.d⟫ = ⟪V, R⟫ - B.mass * g * ⟪V, n t⟫ := by
    have h1 := congrArg (fun x ↦ ⟪V, x⟫) hc.newton
    simp only [real_inner_smul_right, inner_sub_right, ← hR] at h1
    rw [← h1]
    have h2 : ⟪V, v t ×₃ ω t⟫ = ⟪V, ω t ×₃ (ω t ×₃ B.d)⟫ := by
      rw [hVd]
      simp only [inner_V3, cross_def]; simp; ring
    simp only [inner_add_right, h2]
    ring
  have e2 : ⟪B.J α, ω t⟫ = -⟪ω t ×₃ B.d, R⟫ := by
    have h1 : B.J α = -(B.d ×₃ R) - ω t ×₃ B.J (ω t) :=
      eq_sub_of_add_eq (by rw [hR]; exact hc.euler)
    rw [h1]
    simp only [inner_V3, cross_def]; simp; ring
  have e3 : ⟪B.J (ω t), α⟫ = ⟪B.J α, ω t⟫ := by rw [B.J_symm, real_inner_comm]
  have e4 : ⟪V, n t⟫ = ⟪n t ×₃ ω t, B.d⟫ := by
    have h1 : ⟪v t, n t⟫ = 0 := by rw [real_inner_comm]; exact h.tangent t ht
    rw [hVd, inner_add_left, h1]
    simp only [inner_V3, cross_def]; simp; ring
  have e5 : ⟪v t, R⟫ = -(μ * N t * ‖v t‖) := by
    have h1 : ⟪v t, n t⟫ = 0 := by rw [real_inner_comm]; exact h.tangent t ht
    have h2 := norm_ne_zero_iff.2 (h.sliding t ht)
    rw [hR, slipForce, real_inner_smul_right, inner_sub_right, real_inner_smul_right, h1,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  have e6 : ⟪V, R⟫ = ⟪v t, R⟫ + ⟪ω t ×₃ B.d, R⟫ := by rw [hVd, inner_add_left]
  rw [← hVd, real_inner_comm V (A + v t ×₃ ω t + α ×₃ B.d), inner_zero_right, zero_add, e3, e2]
  linear_combination 2 * e1 - 2 * (B.mass * g) * e4 + 2 * e6 + 2 * e5

theorem exists_inertia_bound (B : RigidBody) : ∃ c > 0, ∀ a : V3, c * ‖a‖ ^ 2 ≤ ⟪B.J a, a⟫ := by
  obtain ⟨k, hk⟩ : ∃ k, k = ‖(B.J.symm : V3 →L[ℝ] V3)‖ + 1 := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  refine ⟨1 / k, by positivity, fun a ↦ ?_⟩
  have h1 : 0 ≤ ⟪B.J (a - (1 / k) • B.J.symm a), a - (1 / k) • B.J.symm a⟫ := by
    rcases eq_or_ne (a - (1 / k) • B.J.symm a) 0 with h | h
    · rw [h]; simp
    · exact (B.J_pos _ h).le
  have h2 : ⟪B.J a, B.J.symm a⟫ = ‖a‖ ^ 2 := by
    rw [B.J_symm, B.J.apply_symm_apply, real_inner_self_eq_norm_sq]
  have h3 : ⟪a, B.J.symm a⟫ ≤ k * ‖a‖ ^ 2 := by
    have h4 := (B.J.symm : V3 →L[ℝ] V3).le_opNorm a
    have h5 := real_inner_le_norm a (B.J.symm a)
    have h6 : ‖B.J.symm a‖ ≤ k * ‖a‖ := h4.trans (by rw [hk]; gcongr; linarith)
    have := mul_le_mul_of_nonneg_left h6 (norm_nonneg a)
    linarith
  rw [map_sub, map_smul, B.J.apply_symm_apply, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, h2,
    real_inner_self_eq_norm_sq] at h1
  have h7 : 1 / k * (1 / k * ⟪a, B.J.symm a⟫) ≤ 1 / k * ‖a‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / k * (1 / k))
    calc _ = 1 / k * (1 / k) * ⟪a, B.J.symm a⟫ := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  linarith

theorem exists_load_bound (B : RigidBody) (g : ℝ) : ∃ c ≥ 0, ∀ n ω : V3, ⟪n, n⟫ = 1 →
    -B.slipLoad g n ω ≤ g + c * ‖ω‖ ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = ‖(B.J.symm : V3 →L[ℝ] V3)‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖(B.J : V3 →L[ℝ] V3)‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  refine ⟨(a * b + 1) * ‖B.d‖, by positivity, fun n ω hn ↦ ?_⟩
  have hn1 : ‖n‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hn
    have h1 : (‖n‖ - 1) * (‖n‖ + 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 h1).resolve_right (by linarith [norm_nonneg n])]
  have h1 : ‖B.freeSpin ω‖ ≤ a * b * ‖ω‖ ^ 2 := by
    rw [freeSpin, norm_neg]
    calc ‖B.J.symm (ω ×₃ B.J ω)‖ ≤ a * ‖ω ×₃ B.J ω‖ := by
          rw [ha]; exact (B.J.symm : V3 →L[ℝ] V3).le_opNorm _
      _ ≤ a * (‖ω‖ * (b * ‖ω‖)) := by
          gcongr
          refine (norm_cross_le _ _).trans ?_
          gcongr
          rw [hb]; exact (B.J : V3 →L[ℝ] V3).le_opNorm _
      _ = _ := by ring
  have h2 : ‖B.freeSpin ω ×₃ B.d + ω ×₃ (ω ×₃ B.d)‖ ≤ (a * b + 1) * ‖B.d‖ * ‖ω‖ ^ 2 := by
    calc _ ≤ ‖B.freeSpin ω‖ * ‖B.d‖ + ‖ω‖ * (‖ω‖ * ‖B.d‖) := by
          refine (norm_add_le _ _).trans (add_le_add (norm_cross_le _ _) ?_)
          refine (norm_cross_le _ _).trans ?_
          gcongr
          exact norm_cross_le _ _
      _ ≤ a * b * ‖ω‖ ^ 2 * ‖B.d‖ + ‖ω‖ * (‖ω‖ * ‖B.d‖) := by gcongr
      _ = _ := by ring
  have h3 : -B.slipLoad g n ω = g + ⟪n, B.freeSpin ω ×₃ B.d + ω ×₃ (ω ×₃ B.d)⟫ := by
    rw [slipLoad, freeAccel, inner_sub_right, inner_sub_right, inner_neg_right,
      real_inner_smul_right, hn, inner_add_right]
    ring
  have h4 := real_inner_le_norm n (B.freeSpin ω ×₃ B.d + ω ×₃ (ω ×₃ B.d))
  rw [hn1, one_mul] at h4
  rw [h3]
  linarith

/-- **Below `μMin` the normal force stays bounded**, for every rigid body in space. -/
theorem SlipMotion.force_bounded (h : B.SlipMotion g μ n ω v N t₀ T) (hμ : 0 ≤ μ) (hμ' : μ < B.μMin)
    (hg : 0 ≤ g) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo t₀ T) : ∃ C, ∀ t ∈ Ioo t₁ T, N t ≤ C := by
  obtain ⟨c, hc, hJ⟩ := B.exists_inertia_bound
  obtain ⟨c', hc', hL⟩ := B.exists_load_bound g
  have hm := B.mass_pos
  have hanti : AntitoneOn (fun t ↦ B.energy g (n t) (ω t) (v t)) (Ioo t₀ T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun t ht ↦ (h.hasDerivAt_energy ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
      fun t ht ↦ ?_ <;> rw [interior_Ioo] at ht
    · exact (h.hasDerivAt_energy ht).differentiableAt.differentiableWithinAt
    · rw [(h.hasDerivAt_energy ht).deriv]
      obtain ⟨α, A, -, -, hcon, -⟩ := h.contact t ht
      have := mul_nonneg (mul_nonneg hμ hcon.normal_nonneg) (norm_nonneg (v t))
      linarith
  obtain ⟨E, hE⟩ : ∃ E, E = B.energy g (n t₁) (ω t₁) (v t₁) + 2 * (B.mass * g * ‖B.d‖) := ⟨_, rfl⟩
  have hδ : 0 < (1 - μ / B.μMin) / B.mass :=
    div_pos (sub_pos.2 ((div_lt_one B.μMin_pos).2 hμ')) hm
  refine ⟨(g + c' * (E / c)) / ((1 - μ / B.μMin) / B.mass), fun t ht ↦ ?_⟩
  have ht' : t ∈ Ioo t₀ T := ⟨ht₁.1.trans ht.1, ht.2⟩
  obtain ⟨α, A, -, -, hcon, -⟩ := h.contact t ht'
  have hn := h.unit t ht'
  have h1 := hanti ht₁ ht' ht.1.le
  simp only at h1
  have h2 : -‖B.d‖ ≤ ⟪n t, B.d⟫ := by
    have h3 := abs_real_inner_le_norm (n t) B.d
    have h4 : ‖n t‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at hn
      have h1 : (‖n t‖ - 1) * (‖n t‖ + 1) = 0 := by linarith
      linarith [(mul_eq_zero.1 h1).resolve_right (by linarith [norm_nonneg (n t)])]
    rw [h4, one_mul] at h3
    exact (abs_le.1 h3).1
  have h3 : c * ‖ω t‖ ^ 2 ≤ E := by
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hm.le hg)
    have h5 : 0 ≤ B.mass * ⟪v t + ω t ×₃ B.d, v t + ω t ×₃ B.d⟫ :=
      mul_nonneg hm.le real_inner_self_nonneg
    have h6 := hJ (ω t)
    have h7 : B.energy g (n t) (ω t) (v t) = B.mass * ⟪v t + ω t ×₃ B.d, v t + ω t ×₃ B.d⟫ +
      ⟪B.J (ω t), ω t⟫ + 2 * (B.mass * g * ⟪n t, B.d⟫) := rfl
    linarith
  have h4 : ‖ω t‖ ^ 2 ≤ E / c := by rw [le_div_iff₀ hc]; linarith
  have h5 := (h.hasDerivAt_state ht').1
  have h6 := mul_le_mul_of_nonneg_right
    (slipCoeff_lower_bound (v := v t) hn (h.tangent t ht') hμ hμ'.le) hcon.normal_nonneg
  have h7 := hL (n t) (ω t) hn
  have h8 := mul_le_mul_of_nonneg_left h4 hc'
  rw [le_div_iff₀ hδ]
  linarith

/-! ### Which bodies only attract -/

variable (B) in
/-- The response is the same in all directions perpendicular to `d`. -/
def IsRodLike : Prop := ∀ x : V3, ⟪B.d, x⟫ = 0 → B.resp x = ‖B.resp‖ • x

theorem IsRodLike.resp_eq (hB : B.IsRodLike) (x : V3) :
    B.resp x = ‖B.resp‖ • x - ((‖B.resp‖ - 1 / B.mass) / ⟪B.d, B.d⟫ * ⟪B.d, x⟫) • B.d := by
  have hd : ⟪B.d, B.d⟫ ≠ 0 := (real_inner_self_pos.2 B.d_ne).ne'
  have h1 := hB (x - (⟪B.d, x⟫ / ⟪B.d, B.d⟫) • B.d) (by
    rw [inner_sub_right, real_inner_smul_right]; field_simp; ring)
  rw [map_sub, map_smul, resp_d, sub_eq_iff_eq_add] at h1
  rw [h1, smul_sub, smul_smul, smul_smul, sub_add, ← sub_smul]
  congr 2
  field_simp

/-- For a rod-like body the turn rate at a singular state is a square: the part of `d` perpendicular to
the normal and to the sliding direction. -/
theorem IsRodLike.turnRate_eq (hB : B.IsRodLike) {n v : V3} (hn : ⟪n, n⟫ = 1) (hnv : ⟪n, v⟫ = 0)
    (hv : v ≠ 0) (hp : B.slipCoeff μ n v = 0) :
    B.turnRate μ n v = μ / ‖v‖ * (‖B.resp‖ * ((‖B.resp‖ - 1 / B.mass) / ⟪B.d, B.d⟫) *
      ‖B.d - ⟪B.d, n⟫ • n - (⟪B.d, v⟫ / ‖v‖ ^ 2) • v‖ ^ 2) := by
  obtain ⟨l, hl⟩ : ∃ l, l = ‖B.resp‖ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (‖B.resp‖ - 1 / B.mass) / ⟪B.d, B.d⟫ := ⟨_, rfl⟩
  have hr (x : V3) : B.resp x = l • x - (δ * ⟪B.d, x⟫) • B.d := by rw [hl, hδ]; exact hB.resp_eq x
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hvn : ⟪v, n⟫ = 0 := by rw [real_inner_comm, hnv]
  rw [turnRate, ← hδ, ← hl,
    ← real_inner_self_eq_norm_sq (B.d - ⟪B.d, n⟫ • n - (⟪B.d, v⟫ / ‖v‖ ^ 2) • v)]
  congr 1
  obtain ⟨p, hpd⟩ : ∃ p, p = ⟪B.d, n⟫ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ⟪B.d, v⟫ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ⟪B.d, B.d⟫ := ⟨_, rfl⟩
  have hnd : ⟪n, B.d⟫ = p := by rw [hpd, real_inner_comm]
  have hvd : ⟪v, B.d⟫ = s := by rw [hs, real_inner_comm]
  have e : l = δ * (p - μ / ‖v‖ * s) * p := by
    have h1 := hp
    rw [slipCoeff, hr] at h1
    simp only [inner_sub_right, real_inner_smul_right, hn, hnv, hnd, ← hpd, ← hs] at h1
    linarith
  simp only [hr, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hn, hnv,
    hvn, hnd, hvd, hvv, ← hpd, ← hs, ← hD]
  generalize μ / ‖v‖ = k at e ⊢
  have hw : ‖v‖ ^ 2 ≠ 0 := by positivity
  generalize ‖v‖ ^ 2 = w at hw ⊢
  field_simp
  linear_combination ((l - δ * p ^ 2 - δ * (D - p ^ 2)) * w + δ * s ^ 2) * e

/-- **Which rigid bodies only attract.** For every `μ > μMin`: at no singular state the contact force
turns the sliding direction away from the paradox if and only if the body is rod-like. -/
theorem forall_turnRate_nonneg_iff (hμ : B.μMin < μ) :
    (∀ n v : V3, ⟪n, n⟫ = 1 → ⟪n, v⟫ = 0 → v ≠ 0 → B.slipCoeff μ n v = 0 → 0 ≤ B.turnRate μ n v) ↔
      B.IsRodLike := by
  constructor
  · intro H
    obtain ⟨u₁, u₂, u₃, l₂, h⟩ := B.exists_axes
    rcases h.le.lt_or_eq with hl | hl
    · obtain ⟨n, h1, -, -, v, h2, h3, h4, h5⟩ := exists_both_of_lt hμ h hl
      exact absurd (H n v h1 h2 h3 h4) h5.not_ge
    · intro x hx
      have g2 : ⟪u₂, B.d⟫ = 0 := by simpa using h.inner_d 0 1 0
      have g3 : ⟪u₃, B.d⟫ = 0 := by simpa using h.inner_d 0 0 1
      have g1 : ⟪u₁, x⟫ = 0 := by
        have h1 := h.expand B.d
        rw [g2, g3, zero_smul, zero_smul, add_zero, add_zero] at h1
        rw [h1, real_inner_smul_left] at hx
        exact (mul_eq_zero.1 hx).resolve_left h.side.ne'
      have h1 := h.expand x
      rw [g1, zero_smul, zero_add] at h1
      rw [h1, map_add, map_smul, map_smul, h.e2, h.e3, hl, smul_add, smul_comm, smul_comm _ ‖B.resp‖ u₃]
  · intro hB n v hn hnv hv hp
    rw [hB.turnRate_eq hn hnv hv hp]
    have h1 := (B.μMin_pos.trans hμ).le
    have h2 := B.lt_norm_resp
    have h3 : 0 ≤ (‖B.resp‖ - 1 / B.mass) / ⟪B.d, B.d⟫ :=
      div_nonneg (by linarith) real_inner_self_nonneg
    positivity

/-- A body with equal moments of inertia `I` about all axes through the centre of mass perpendicular to
`d` is rod-like. -/
theorem isRodLike_of_inertia {I : ℝ} (hI : 0 < I) (h : ∀ x : V3, ⟪B.d, x⟫ = 0 → B.J x = I • x) :
    B.IsRodLike ∧ ‖B.resp‖ = 1 / B.mass + ⟪B.d, B.d⟫ / I := by
  have key (x : V3) (hx : ⟪B.d, x⟫ = 0) :
      B.resp x = (1 / B.mass + ⟪B.d, B.d⟫ / I) • x := by
    have h1 : B.J.symm (B.d ×₃ x) = (1 / I) • (B.d ×₃ x) := by
      rw [B.J.symm_apply_eq, map_smul, h _ (inner_cross_self_left _ _), smul_smul,
        one_div_mul_cancel hI.ne', one_smul]
    have h2 : (B.d ×₃ x) ×₃ B.d = ⟪B.d, B.d⟫ • x - ⟪B.d, x⟫ • B.d := by
      ext i; fin_cases i <;> simp only [cross_def, inner_V3] <;> simp <;> ring
    have h3 : ((1 / I) • (B.d ×₃ x)) ×₃ B.d = (1 / I) • ((B.d ×₃ x) ×₃ B.d) := by
      ext i; fin_cases i <;> simp [cross_def] <;> ring
    rw [resp_apply, h1, h3, h2, hx, zero_smul, sub_zero, smul_smul, add_smul]
    congr 2; ring
  obtain ⟨u₁, u₂, u₃, l₂, hu⟩ := B.exists_axes
  have h4 : ⟪B.d, u₃⟫ = 0 := by
    rw [real_inner_comm]; simpa using hu.inner_d 0 0 1
  have h5 : ‖B.resp‖ = 1 / B.mass + ⟪B.d, B.d⟫ / I := by
    have h6 := congrArg (fun y ↦ ⟪y, u₃⟫) (hu.e3.symm.trans (key u₃ h4))
    simpa only [real_inner_smul_left, hu.h33, mul_one] using h6
  exact ⟨fun x hx ↦ by rw [h5]; exact key x hx, h5⟩

/-- For these bodies `μMin` is the value of the plane, with the radius of gyration `√(I / m)`. -/
theorem μMin_eq_of_inertia {I : ℝ} (hI : 0 < I) (h : ∀ x : V3, ⟪B.d, x⟫ = 0 → B.J x = I • x) :
    B.μMin = LeanPainleve.μMin (√(I / B.mass)) ‖B.d‖ := by
  have hm := B.mass_pos
  have hd : 0 < ‖B.d‖ := norm_pos_iff.2 B.d_ne
  rw [μMin, (isRodLike_of_inertia hI h).2, LeanPainleve.μMin, sq_sqrt (by positivity),
    real_inner_self_eq_norm_sq, mul_assoc 2 (√_), ← sqrt_mul (by positivity)]
  have h1 : I / B.mass * (I / B.mass + ‖B.d‖ ^ 2) =
      I ^ 2 * (1 / B.mass * (1 / B.mass + ‖B.d‖ ^ 2 / I)) := by field_simp
  rw [h1, sqrt_mul (sq_nonneg I), sqrt_sq hI.le, add_sub_cancel_left]
  field_simp

/-- A body of mass 1 whose moments of inertia are 1, 1 and 2 is not rod-like if `d` is perpendicular
to the axis with the moment 2. -/
theorem exists_not_isRodLike : ∃ B : RigidBody, ¬ B.IsRodLike := by
  obtain ⟨e, he⟩ : ∃ e : V3, e = EuclideanSpace.single 0 1 := ⟨_, rfl⟩
  have hee : ⟪e, e⟫ = 1 := by rw [he]; simp
  obtain ⟨P, hP⟩ : ∃ P : V3 →L[ℝ] V3, P = (innerSL ℝ e).smulRight e := ⟨_, rfl⟩
  have hPa (a : V3) : P a = ⟪e, a⟫ • e := by rw [hP]; rfl
  let J : V3 ≃L[ℝ] V3 := ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℝ V3 + P) (ContinuousLinearMap.id ℝ V3 - (1 / 2 : ℝ) • P)
    (by
      ext1 a
      simp only [ContinuousLinearMap.comp_apply]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, hPa]
      rw [inner_sub_right]
      simp only [real_inner_smul_right, hee]
      module)
    (by
      ext1 a
      simp only [ContinuousLinearMap.comp_apply]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, hPa]
      rw [inner_add_right]
      simp only [real_inner_smul_right, hee]
      module)
  have hJ (a : V3) : J a = a + ⟪e, a⟫ • e := by rw [← hPa]; rfl
  have hJs (a : V3) : J.symm a = a - (1 / 2 : ℝ) • (⟪e, a⟫ • e) := by rw [← hPa]; rfl
  refine ⟨⟨1, J, EuclideanSpace.single 2 1, one_pos, fun a b ↦ ?_, fun a ha ↦ ?_, by simp⟩, fun h ↦ ?_⟩
  · rw [hJ, hJ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a e]
    ring
  · rw [hJ, inner_add_left, real_inner_smul_left]
    have := real_inner_self_pos.2 ha
    have := mul_self_nonneg ⟪e, a⟫
    linarith
  · have h0 := h (EuclideanSpace.single 0 1) (by simp [inner_V3])
    have h1 := h (EuclideanSpace.single 1 1) (by simp [inner_V3])
    rw [resp_apply] at h0 h1
    dsimp only at h0 h1
    rw [hJs] at h0 h1
    simp only [he] at h0 h1
    have h2 := congrFun (congrArg WithLp.ofLp h0) 0
    have h3 := congrFun (congrArg WithLp.ofLp h1) 1
    simp [cross_def, inner_V3] at h2 h3
    rw [← h2] at h3
    norm_num at h3

end RigidBody

end LeanPainleve
