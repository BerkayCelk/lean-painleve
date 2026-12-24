import LeanPainleve.TransversalFlow

/-!
# A rigid body in space

A rigid body slides on a rough horizontal floor on one point `P` that is fixed in the body. All
vectors are given by their components in a frame fixed to the body, as in Euler's equations: the
upward unit normal `n` of the floor, the angular velocity `ω` and the velocity `v` of `P`. The centre of
mass has the constant position `d` relative to `P`, and the inertia `J` about the centre of mass is constant.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

/-- Three-dimensional Euclidean space. -/
abbrev V3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The cross product as a linear map in both arguments. -/
noncomputable def crossLin : V3 →ₗ[ℝ] V3 →ₗ[ℝ] V3 :=
  LinearMap.mk₂ ℝ (fun a b ↦ !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0])
    (fun a a' b ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c a b ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun a b b' ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c a b ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- The cross product of two vectors. -/
noncomputable def cross (a b : V3) : V3 := crossLin a b

@[inherit_doc] infixl:74 " ×₃ " => cross

section Cross

variable (a b c : V3)

theorem cross_def : a ×₃ b =
    !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := rfl

theorem inner_V3 : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem cross_add_right : a ×₃ (b + c) = a ×₃ b + a ×₃ c := map_add _ _ _
theorem cross_sub_right : a ×₃ (b - c) = a ×₃ b - a ×₃ c := map_sub _ _ _
theorem cross_smul_right (s : ℝ) : a ×₃ (s • b) = s • (a ×₃ b) := map_smul _ _ _
theorem cross_neg_right : a ×₃ (-b) = -(a ×₃ b) := map_neg _ _
theorem cross_add_left : (a + b) ×₃ c = a ×₃ c + b ×₃ c := by simp [cross]
theorem cross_sub_left : (a - b) ×₃ c = a ×₃ c - b ×₃ c := by simp [cross]
theorem cross_smul_left (s : ℝ) : (s • a) ×₃ b = s • (a ×₃ b) := by simp [cross]
theorem cross_neg_left : (-a) ×₃ b = -(a ×₃ b) := by simp [cross]

theorem inner_cross_self_left : ⟪a, a ×₃ b⟫ = 0 := by rw [inner_V3, cross_def]; simp; ring
theorem inner_cross_self_right : ⟪b, a ×₃ b⟫ = 0 := by rw [inner_V3, cross_def]; simp; ring
theorem inner_cross_perm : ⟪a, b ×₃ c⟫ = ⟪b, c ×₃ a⟫ := by
  rw [inner_V3, inner_V3, cross_def, cross_def]; simp; ring
theorem inner_cross_swap : ⟪a, b ×₃ c⟫ = -⟪b, a ×₃ c⟫ := by
  rw [inner_V3, inner_V3, cross_def, cross_def]; simp; ring
theorem inner_cross_cross : ⟪a ×₃ b, a ×₃ b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [inner_V3, cross_def]; simp; ring

theorem contDiff_cross {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {f h : F → V3} {x : F} (hf : ContDiffAt ℝ n f x) (hh : ContDiffAt ℝ n h x) :
    ContDiffAt ℝ n (fun x ↦ f x ×₃ h x) x := by
  have hc {f : F → V3} (hf : ContDiffAt ℝ n f x) (i : Fin 3) : ContDiffAt ℝ n (fun x ↦ f x i) x :=
    contDiffAt_euclidean.1 hf i
  refine contDiffAt_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp only [cross_def] <;> simp <;>
    exact ((hc hf _).mul (hc hh _)).sub ((hc hf _).mul (hc hh _))

end Cross

/-- A rigid body with a contact point `P`. -/
structure RigidBody where
  /-- Mass. -/
  mass : ℝ
  /-- Inertia tensor about the centre of mass, in the body frame. -/
  J : V3 ≃L[ℝ] V3
  /-- Position of the centre of mass relative to `P`, in the body frame. -/
  d : V3
  mass_pos : 0 < mass
  J_symm : ∀ a b, ⟪J a, b⟫ = ⟪a, J b⟫
  J_pos : ∀ a, a ≠ 0 → 0 < ⟪J a, a⟫
  d_ne : d ≠ 0

namespace RigidBody

variable (B : RigidBody) {g μ : ℝ} {n ω v α A R : V3} {N : ℝ}

/-- Newton's and Euler's equations at one instant. `α` is the angular acceleration, `A` the
acceleration of `P` and `R` the contact force at `P`. -/
structure Dynamics (g : ℝ) (n ω α A R : V3) : Prop where
  newton : B.mass • (A + α ×₃ B.d + ω ×₃ (ω ×₃ B.d)) = R - (B.mass * g) • n
  euler : B.J α + ω ×₃ B.J ω = -(B.d ×₃ R)

/-- Contact force during slip: normal force `N` and Coulomb friction. -/
noncomputable def slipForce (μ N : ℝ) (n v : V3) : V3 := N • (n - (μ / ‖v‖) • v)

/-- Consistent contact while `P` slides with velocity `v`. -/
structure SlipContact (g μ : ℝ) (n ω v α A : V3) (N : ℝ) : Prop extends
    B.Dynamics g n ω α A (slipForce μ N n v) where
  normal_nonneg : 0 ≤ N
  accel_nonneg : 0 ≤ ⟪n, A⟫
  complementarity : N * ⟪n, A⟫ = 0

/-- Slip motion during `(t₀, T)`. The first two derivatives are those of a vector fixed in space and
of the body components of the velocity of `P`. -/
structure SlipMotion (g μ : ℝ) (n ω v : ℝ → V3) (N : ℝ → ℝ) (t₀ T : ℝ) : Prop where
  unit : ∀ t ∈ Ioo t₀ T, ⟪n t, n t⟫ = 1
  tangent : ∀ t ∈ Ioo t₀ T, ⟪n t, v t⟫ = 0
  sliding : ∀ t ∈ Ioo t₀ T, v t ≠ 0
  normal : ∀ t ∈ Ioo t₀ T, HasDerivAt n (n t ×₃ ω t) t
  contact : ∀ t ∈ Ioo t₀ T, ∃ α A, HasDerivAt ω α t ∧ HasDerivAt v (A + v t ×₃ ω t) t ∧
    B.SlipContact g μ (n t) (ω t) (v t) α A (N t) ∧ ⟪n t, A⟫ = 0

/-- Acceleration of `P` caused by a force `R` at `P`. -/
noncomputable def resp : V3 →L[ℝ] V3 := LinearMap.toContinuousLinearMap
  ((1 / B.mass) • LinearMap.id + (crossLin.flip B.d).comp
    ((B.J.symm : V3 →L[ℝ] V3).toLinearMap.comp (crossLin B.d)))

theorem resp_apply (R : V3) :
    B.resp R = (1 / B.mass) • R + B.J.symm (B.d ×₃ R) ×₃ B.d := rfl

theorem J_symm_symm (a b : V3) : ⟪B.J.symm a, b⟫ = ⟪a, B.J.symm b⟫ := by
  have := B.J_symm (B.J.symm a) (B.J.symm b)
  simpa using this.symm

theorem inner_resp (R S : V3) :
    ⟪B.resp R, S⟫ = 1 / B.mass * ⟪R, S⟫ + ⟪B.J.symm (B.d ×₃ R), B.d ×₃ S⟫ := by
  rw [resp_apply, inner_add_left, real_inner_smul_left,
    real_inner_comm S (B.J.symm (B.d ×₃ R) ×₃ B.d), inner_cross_perm]

theorem resp_symm (R S : V3) : ⟪B.resp R, S⟫ = ⟪R, B.resp S⟫ := by
  rw [real_inner_comm (B.resp S) R, inner_resp, inner_resp, J_symm_symm, real_inner_comm R S,
    real_inner_comm (B.J.symm (B.d ×₃ S)) (B.d ×₃ R)]

theorem J_symm_pos {a : V3} (ha : a ≠ 0) : 0 < ⟪B.J.symm a, a⟫ := by
  have := B.J_pos (B.J.symm a) (by simpa using ha)
  rw [real_inner_comm] at this
  simpa using this

theorem resp_pos (R : V3) : 1 / B.mass * ⟪R, R⟫ ≤ ⟪B.resp R, R⟫ := by
  rw [inner_resp]
  rcases eq_or_ne (B.d ×₃ R) 0 with h | h
  · rw [h]; simp
  · linarith [B.J_symm_pos h]

/-- Coefficient of the normal force in the normal acceleration of `P` during slip. -/
noncomputable def slipCoeff (μ : ℝ) (n v : V3) : ℝ := ⟪n, B.resp (n - (μ / ‖v‖) • v)⟫

/-- Angular acceleration without contact force. -/
noncomputable def freeSpin (ω : V3) : V3 := -B.J.symm (ω ×₃ B.J ω)

/-- Acceleration of `P` without contact force. -/
noncomputable def freeAccel (g : ℝ) (n ω : V3) : V3 :=
  -(g • n) - B.freeSpin ω ×₃ B.d - ω ×₃ (ω ×₃ B.d)

/-- Normal acceleration of `P` without contact force. -/
noncomputable def slipLoad (g : ℝ) (n ω : V3) : ℝ := ⟪n, B.freeAccel g n ω⟫

/-- The accelerations are determined by the contact force. -/
theorem dynamics_iff : B.Dynamics g n ω α A R ↔
    α = B.freeSpin ω - B.J.symm (B.d ×₃ R) ∧ A = B.resp R + B.freeAccel g n ω := by
  have hm := B.mass_pos.ne'
  constructor
  · intro h
    have h1 : α = B.freeSpin ω - B.J.symm (B.d ×₃ R) := by
      have h2 : B.J α = -(ω ×₃ B.J ω) - B.d ×₃ R := by
        rw [eq_sub_iff_add_eq, ← sub_eq_zero]
        have := h.euler
        rw [eq_neg_iff_add_eq_zero] at this
        rw [← this]; abel
      have h3 := congrArg B.J.symm h2
      rwa [B.J.symm_apply_apply, map_sub, map_neg] at h3
    refine ⟨h1, ?_⟩
    have h2 := congrArg (fun x ↦ (1 / B.mass) • x) h.newton
    simp only [smul_smul, one_div_mul_cancel hm, one_smul, smul_sub] at h2
    have h3 : 1 / B.mass * (B.mass * g) = g := by field_simp
    rw [h3] at h2
    have h4 : A = (1 / B.mass) • R - g • n - ω ×₃ (ω ×₃ B.d) - α ×₃ B.d := by
      rw [← h2]; abel
    rw [h4, h1, cross_sub_left, resp_apply, freeAccel]
    abel
  · rintro ⟨h1, h2⟩
    constructor
    · rw [h2, h1, cross_sub_left, resp_apply, freeAccel]
      have h3 : (1 / B.mass) • R + B.J.symm (B.d ×₃ R) ×₃ B.d +
          (-(g • n) - B.freeSpin ω ×₃ B.d - ω ×₃ (ω ×₃ B.d)) +
          (B.freeSpin ω ×₃ B.d - B.J.symm (B.d ×₃ R) ×₃ B.d) + ω ×₃ (ω ×₃ B.d) =
          (1 / B.mass) • R - g • n := by abel
      rw [h3, smul_sub, smul_smul, smul_smul, mul_one_div_cancel hm, one_smul]
    · rw [h1, map_sub, freeSpin, map_neg, B.J.apply_symm_apply, B.J.apply_symm_apply]
      abel

theorem inner_accel (h : B.Dynamics g n ω α A (slipForce μ N n v)) :
    ⟪n, A⟫ = B.slipCoeff μ n v * N + B.slipLoad g n ω := by
  rw [(B.dynamics_iff.1 h).2, slipForce, map_smul, inner_add_right, real_inner_smul_right, slipCoeff,
    slipLoad]
  ring

/-- **The paradox of a rigid body in space.** -/
theorem exists_slipContact_iff : (∃ α A N, B.SlipContact g μ n ω v α A N) ↔
    0 ≤ B.slipLoad g n ω ∨ 0 < B.slipCoeff μ n v := by
  constructor
  · rintro ⟨α, A, N, h⟩
    by_contra! hc
    have h1 := B.inner_accel h.toDynamics
    nlinarith [h.normal_nonneg, h.accel_nonneg]
  · intro h
    have key (N : ℝ) := B.dynamics_iff (g := g) (n := n) (ω := ω) (R := slipForce μ N n v) |>.2 ⟨rfl, rfl⟩
    rcases le_or_gt 0 (B.slipLoad g n ω) with hb | hb
    · refine ⟨_, _, 0, key 0, le_rfl, ?_, zero_mul _⟩
      rw [B.inner_accel (key 0)]; simpa using hb
    · have hp := h.resolve_left hb.not_ge
      have h0 : ⟪n, _⟫ = _ := B.inner_accel (key (-B.slipLoad g n ω / B.slipCoeff μ n v))
      have h1 : B.slipCoeff μ n v * (-B.slipLoad g n ω / B.slipCoeff μ n v) + B.slipLoad g n ω = 0 := by
        field_simp; ring
      rw [h1] at h0
      exact ⟨_, _, _, key _, (div_pos (by linarith) hp).le, h0.ge, by rw [h0, mul_zero]⟩

end RigidBody

end LeanPainleve
