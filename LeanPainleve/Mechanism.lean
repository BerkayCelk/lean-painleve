import LeanPainleve.Critical

/-!
# Planar mechanisms with one contact point

A mechanism touches the floor at one point `P`. Its shape is a vector `φ` of a finite-dimensional
space `E`, for example the list of its joint angles. Gravity, the normal force `N` and the
friction force `F` at `P` are the only external forces; there are no motors and no friction in the
joints.

Main results: along the floor the normal force satisfies `slipCoeff * N + slipLoad = 0`, and there
is no consistent solution if both coefficients are negative.
-/

namespace LeanPainleve

open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A planar mechanism with one contact point `P` and shape space `E`. -/
structure Mechanism (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Total mass. -/
  mass : ℝ
  /-- Horizontal position of the centre of mass relative to `P`. -/
  X : E → ℝ
  /-- Height of the centre of mass above `P`. -/
  Y : E → ℝ
  /-- The kinetic energy relative to the centre of mass is `K φ w w / 2` at shape velocity `w`. -/
  K : E → E →L[ℝ] E →L[ℝ] ℝ
  mass_pos : 0 < mass
  smooth_X : ContDiff ℝ 2 X
  smooth_Y : ContDiff ℝ 2 Y
  smooth_K : ContDiff ℝ 1 K
  K_symm : ∀ φ w e, K φ w e = K φ e w
  K_pos : ∀ φ w, w ≠ 0 → 0 < K φ w w

namespace Mechanism

variable (M : Mechanism E) {g μ : ℝ} {φ w a : E} {aₜ aₙ N F : ℝ}

/-- Equations of motion at one instant: shape `φ`, shape velocity `w`, shape acceleration `a`,
acceleration `(aₜ, aₙ)` of `P`, contact force `(F, N)`. The first two are Newton's law for the
centre of mass; `shape` is Lagrange's equation, tested with every direction `e`. -/
structure Dynamics (g : ℝ) (φ w a : E) (aₜ aₙ N F : ℝ) : Prop where
  tangential : M.mass * (aₜ + fderiv ℝ M.X φ a + fderiv ℝ (fderiv ℝ M.X) φ w w) = F
  normal : M.mass * (aₙ + fderiv ℝ M.Y φ a + fderiv ℝ (fderiv ℝ M.Y) φ w w) = N - M.mass * g
  shape : ∀ e, M.K φ a e + fderiv ℝ M.K φ w w e - fderiv ℝ M.K φ e w w / 2 =
    -(fderiv ℝ M.X φ e * F + fderiv ℝ M.Y φ e * N)

/-- Consistent contact while `P` slides in the negative direction. -/
structure SlipContact (g μ : ℝ) (φ w a : E) (aₜ aₙ N F : ℝ) : Prop extends
    M.Dynamics g φ w a aₜ aₙ N F where
  friction : F = μ * N
  normal_nonneg : 0 ≤ N
  accel_nonneg : 0 ≤ aₙ
  complementarity : N * aₙ = 0

/-- The shape vector `v` with `K φ v = f`. -/
noncomputable def solve (φ : E) (f : E →L[ℝ] ℝ) : E := (M.K φ).inverse f

/-- Generalised inertial force at shape velocity `w`. -/
noncomputable def inertial (φ w : E) : E →L[ℝ] ℝ :=
  fderiv ℝ M.K φ w w - (1 / 2 : ℝ) • ((fderiv ℝ M.K φ).flip w).flip w

/-- Direction in which the contact force accelerates the shape during slip, up to sign. -/
noncomputable def response (μ : ℝ) (φ : E) : E :=
  M.solve φ (fderiv ℝ M.Y φ + μ • fderiv ℝ M.X φ)

/-- Normal acceleration of `P` per unit of normal force. -/
noncomputable def slipCoeff (μ : ℝ) (φ : E) : ℝ :=
  1 / M.mass + fderiv ℝ M.Y φ (M.response μ φ)

/-- Normal acceleration of `P` without contact force. -/
noncomputable def slipLoad (g : ℝ) (φ w : E) : ℝ :=
  -g + fderiv ℝ M.Y φ (M.solve φ (M.inertial φ w)) - fderiv ℝ (fderiv ℝ M.Y) φ w w

theorem inertial_apply (φ w e : E) :
    M.inertial φ w e = fderiv ℝ M.K φ w w e - fderiv ℝ M.K φ e w w / 2 := by
  simp [inertial]; ring

theorem K_injective (φ : E) : Function.Injective (M.K φ) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  by_contra h
  have := M.K_pos φ w h
  simp [hw] at this

section Finite

variable [FiniteDimensional ℝ E]

theorem K_isInvertible (φ : E) : (M.K φ).IsInvertible := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  let e := LinearEquiv.ofInjectiveOfFinrankEq (M.K φ).toLinearMap (M.K_injective φ) hd
  exact ⟨e.toContinuousLinearEquiv, by ext; rfl⟩

@[simp] theorem K_solve (φ : E) (f : E →L[ℝ] ℝ) : M.K φ (M.solve φ f) = f := by
  obtain ⟨e, he⟩ := M.K_isInvertible φ
  rw [solve, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply f

variable {M}

/-- During slip the shape acceleration is determined by the normal force. -/
theorem Dynamics.shape_accel (h : M.Dynamics g φ w a aₜ aₙ N F) (hF : F = μ * N) :
    a = -(N • M.response μ φ + M.solve φ (M.inertial φ w)) := by
  apply M.K_injective φ
  ext e
  have := h.shape e
  simp only [map_neg, map_add, map_smul, response, K_solve, neg_apply, add_apply,
    smul_apply, inertial_apply, smul_eq_mul]
  rw [hF] at this
  linarith

/-- **Force equation.** The normal acceleration of `P` is an affine function of the normal force. -/
theorem Dynamics.normal_accel_eq (h : M.Dynamics g φ w a aₜ aₙ N F) (hF : F = μ * N) :
    aₙ = M.slipCoeff μ φ * N + M.slipLoad g φ w := by
  have hm := M.mass_pos.ne'
  have h1 := h.normal
  rw [h.shape_accel hF] at h1
  simp only [map_neg, map_add, map_smul, smul_eq_mul] at h1
  have h2 : aₙ = N / M.mass - g + (N * fderiv ℝ M.Y φ (M.response μ φ) +
      fderiv ℝ M.Y φ (M.solve φ (M.inertial φ w))) - fderiv ℝ (fderiv ℝ M.Y) φ w w := by
    field_simp
    linarith
  rw [h2, slipCoeff, slipLoad]
  ring

/-- **Painlevé paradox for mechanisms.** If both coefficients are negative, no accelerations and
contact forces are consistent with slip. -/
theorem no_slipContact (hp : M.slipCoeff μ φ < 0) (hb : M.slipLoad g φ w < 0) :
    ¬ ∃ a aₜ aₙ N F, M.SlipContact g μ φ w a aₜ aₙ N F := by
  rintro ⟨a, aₜ, aₙ, N, F, h⟩
  have := h.normal_accel_eq h.friction
  nlinarith [h.normal_nonneg, h.accel_nonneg]

/-- The accelerations during slip for a given value of the normal force. -/
theorem dynamics_slip (M : Mechanism E) (g μ : ℝ) (φ w : E) (N : ℝ) :
    M.Dynamics g φ w (-(N • M.response μ φ + M.solve φ (M.inertial φ w)))
      (μ * N / M.mass - fderiv ℝ M.X φ (-(N • M.response μ φ + M.solve φ (M.inertial φ w))) -
        fderiv ℝ (fderiv ℝ M.X) φ w w)
      (M.slipCoeff μ φ * N + M.slipLoad g φ w) N (μ * N) := by
  have hm := M.mass_pos.ne'
  refine ⟨?_, ?_, fun e ↦ ?_⟩
  · field_simp; ring
  · simp only [map_neg, map_add, map_smul, smul_eq_mul, slipCoeff, slipLoad]
    field_simp; ring
  · simp only [map_neg, map_add, map_smul, response, K_solve, neg_apply, add_apply,
      smul_apply, inertial_apply, smul_eq_mul]
    ring

/-- The equations of motion with slip are solvable for every value of the normal force. -/
theorem exists_dynamics (M : Mechanism E) (g μ : ℝ) (φ w : E) (N : ℝ) :
    ∃ a aₜ, M.Dynamics g φ w a aₜ (M.slipCoeff μ φ * N + M.slipLoad g φ w) N (μ * N) :=
  ⟨_, _, dynamics_slip M g μ φ w N⟩

/-- Consistent slip exists unless both coefficients are in the paradoxical range. -/
theorem exists_slipContact_iff (M : Mechanism E) (g μ : ℝ) (φ w : E) :
    (∃ a aₜ aₙ N F, M.SlipContact g μ φ w a aₜ aₙ N F) ↔
      0 ≤ M.slipLoad g φ w ∨ 0 < M.slipCoeff μ φ := by
  constructor
  · rintro ⟨a, aₜ, aₙ, N, F, h⟩
    by_contra! hc
    have h1 := h.normal_accel_eq h.friction
    nlinarith [h.normal_nonneg, h.accel_nonneg]
  · rintro (hb | hp)
    · obtain ⟨a, aₜ, h⟩ := exists_dynamics M g μ φ w 0
      exact ⟨a, aₜ, _, 0, _, h, rfl, le_rfl, by simpa using hb, by simp⟩
    · rcases le_or_gt 0 (M.slipLoad g φ w) with hb | hb
      · obtain ⟨a, aₜ, h⟩ := exists_dynamics M g μ φ w 0
        exact ⟨a, aₜ, _, 0, _, h, rfl, le_rfl, by simpa using hb, by simp⟩
      · obtain ⟨a, aₜ, h⟩ := exists_dynamics M g μ φ w (-M.slipLoad g φ w / M.slipCoeff μ φ)
        have h0 : M.slipCoeff μ φ * (-M.slipLoad g φ w / M.slipCoeff μ φ) +
            M.slipLoad g φ w = 0 := by
          field_simp; ring
        exact ⟨a, aₜ, _, _, _, h, rfl, (div_pos (by linarith) hp).le, h0.ge, by rw [h0, mul_zero]⟩

end Finite

end Mechanism

end LeanPainleve
