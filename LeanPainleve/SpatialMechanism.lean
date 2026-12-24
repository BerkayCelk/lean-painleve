import LeanPainleve.TransversalFlow

/-!
# Mechanisms in space, with motors

A mechanism slides on a rough horizontal floor with one contact point `P`. Now the horizontal
directions form an inner product space `H`: `H = ℝ` for a planar mechanism, a plane for a mechanism in
three dimensions. The shape is described by coordinates `φ` in an open subset `dom` of a
finite-dimensional space, for example angles in a range where they are regular coordinates. A
generalised force `Q`, which depends on the shape and its velocity, acts on the shape: motors with
state feedback, springs, or friction in the joints.

If `P` slides with velocity `v`, the friction force is `-(μ N / ‖v‖) • v`. So the coefficient of the
force equation depends on the direction of `v`, and the contact force can turn this direction. The
rate `turnRate` of this effect has no counterpart in the plane.
-/

namespace LeanPainleve

open Real Filter Topology
open scoped RealInnerProductSpace

/-- A mechanism with one contact point `P`, horizontal space `H` and generalised force `Q`. -/
structure SpatialMechanism (E H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- Shapes for which the coordinates are valid. -/
  dom : Set E
  /-- Total mass. -/
  mass : ℝ
  /-- Horizontal position of the centre of mass relative to `P`. -/
  X : E → H
  /-- Height of the centre of mass above `P`. -/
  Y : E → ℝ
  /-- The kinetic energy relative to the centre of mass is `K φ w w / 2` at shape velocity `w`. -/
  K : E → E →L[ℝ] E →L[ℝ] ℝ
  /-- Generalised force on the shape at shape and shape velocity `(φ, w)`. -/
  Q : E × E → E →L[ℝ] ℝ
  isOpen_dom : IsOpen dom
  mass_pos : 0 < mass
  smooth_X : ∀ φ ∈ dom, ContDiffAt ℝ 3 X φ
  smooth_Y : ∀ φ ∈ dom, ContDiffAt ℝ 3 Y φ
  smooth_K : ∀ φ ∈ dom, ContDiffAt ℝ 2 K φ
  smooth_Q : ∀ x : E × E, x.1 ∈ dom → ContDiffAt ℝ 1 Q x
  K_symm : ∀ φ w e, K φ w e = K φ e w
  K_pos : ∀ φ ∈ dom, ∀ w, w ≠ 0 → 0 < K φ w w

namespace SpatialMechanism

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (M : SpatialMechanism E H) {g μ : ℝ} {φ w a : E} {v aₜ F : H} {aₙ N : ℝ}

/-- Equations of motion at one instant: Newton's law for the centre of mass and Lagrange's equation
for the shape. `(aₜ, aₙ)` is the acceleration of `P`, `(F, N)` the contact force. -/
structure Dynamics (g : ℝ) (φ w a : E) (aₜ : H) (aₙ N : ℝ) (F : H) : Prop where
  tangential : M.mass • (aₜ + fderiv ℝ M.X φ a + fderiv ℝ (fderiv ℝ M.X) φ w w) = F
  normal : M.mass * (aₙ + fderiv ℝ M.Y φ a + fderiv ℝ (fderiv ℝ M.Y) φ w w) = N - M.mass * g
  shape : ∀ e, M.K φ a e + fderiv ℝ M.K φ w w e - fderiv ℝ M.K φ e w w / 2 =
    M.Q (φ, w) e - (⟪F, fderiv ℝ M.X φ e⟫ + N * fderiv ℝ M.Y φ e)

/-- Consistent contact while `P` slides with velocity `v ≠ 0`. -/
structure SlipContact (g μ : ℝ) (φ w : E) (v : H) (a : E) (aₜ : H) (aₙ N : ℝ) (F : H) : Prop extends
    M.Dynamics g φ w a aₜ aₙ N F where
  friction : F = -((μ * N / ‖v‖) • v)
  normal_nonneg : 0 ≤ N
  accel_nonneg : 0 ≤ aₙ
  complementarity : N * aₙ = 0

/-- The shape vector `u` with `K φ u = f`. -/
noncomputable def solve (φ : E) (f : E →L[ℝ] ℝ) : E := (M.K φ).inverse f

/-- Generalised force without contact: motors minus inertial forces. -/
noncomputable def free (φ w : E) : E →L[ℝ] ℝ :=
  M.Q (φ, w) - (fderiv ℝ M.K φ w w - (1 / 2 : ℝ) • ((fderiv ℝ M.K φ).flip w).flip w)

/-- Generalised force of the horizontal force `f` at `P`. -/
noncomputable def pull (φ : E) (f : H) : E →L[ℝ] ℝ := (innerSL ℝ f).comp (fderiv ℝ M.X φ)

/-- Direction in which the contact force accelerates the shape during slip, up to sign. -/
noncomputable def response (μ : ℝ) (φ : E) (v : H) : E :=
  M.solve φ (fderiv ℝ M.Y φ - (μ / ‖v‖) • M.pull φ v)

/-- Normal acceleration of `P` per unit of normal force. -/
noncomputable def slipCoeff (μ : ℝ) (φ : E) (v : H) : ℝ :=
  1 / M.mass + fderiv ℝ M.Y φ (M.response μ φ v)

/-- Normal acceleration of `P` without contact force. -/
noncomputable def slipLoad (g : ℝ) (φ w : E) : ℝ :=
  -g - fderiv ℝ M.Y φ (M.solve φ (M.free φ w)) - fderiv ℝ (fderiv ℝ M.Y) φ w w

/-- Horizontal velocity of the centre of mass relative to `P` caused by a unit normal force. -/
noncomputable def coupling (φ : E) : H := fderiv ℝ M.X φ (M.solve φ (fderiv ℝ M.Y φ))

/-- The part of `coupling` perpendicular to the sliding direction. -/
noncomputable def sideCoupling (φ : E) (v : H) : H :=
  M.coupling φ - (⟪v, M.coupling φ⟫ / ‖v‖ ^ 2) • v

/-- Rate at which `slipCoeff` falls per unit of normal force, because this force turns the sliding
direction. -/
noncomputable def turnRate (μ : ℝ) (φ : E) (v : H) : ℝ :=
  μ / ‖v‖ * ⟪fderiv ℝ M.X φ (M.response μ φ v), M.sideCoupling φ v⟫

theorem free_apply (φ w e : E) :
    M.free φ w e = M.Q (φ, w) e - (fderiv ℝ M.K φ w w e - fderiv ℝ M.K φ e w w / 2) := by
  simp [free]; ring

theorem pull_apply (φ e : E) (f : H) : M.pull φ f e = ⟪f, fderiv ℝ M.X φ e⟫ := rfl

/-- In the plane the sliding direction cannot turn. -/
theorem turnRate_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : SpatialMechanism E ℝ) (μ : ℝ) (φ : E) (v : ℝ) : M.turnRate μ φ v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [turnRate]
  · have : M.sideCoupling φ v = 0 := by
      rw [sideCoupling, norm_eq_abs, sq_abs]
      simp
      field_simp
      ring
    rw [turnRate, this, inner_zero_right, mul_zero]

section Finite

variable [FiniteDimensional ℝ E] {M}

omit [FiniteDimensional ℝ E] in
theorem K_injective (hφ : φ ∈ M.dom) : Function.Injective (M.K φ) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  by_contra h
  have := M.K_pos φ hφ w h
  simp [hw] at this

theorem K_isInvertible (hφ : φ ∈ M.dom) : (M.K φ).IsInvertible := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  let e := LinearEquiv.ofInjectiveOfFinrankEq (M.K φ).toLinearMap (K_injective hφ) hd
  exact ⟨e.toContinuousLinearEquiv, by ext; rfl⟩

theorem K_solve (hφ : φ ∈ M.dom) (f : E →L[ℝ] ℝ) : M.K φ (M.solve φ f) = f := by
  obtain ⟨e, he⟩ := K_isInvertible hφ
  rw [solve, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply f

omit [FiniteDimensional ℝ E] in
theorem solve_add (φ : E) (f f' : E →L[ℝ] ℝ) : M.solve φ (f + f') = M.solve φ f + M.solve φ f' :=
  map_add _ _ _

omit [FiniteDimensional ℝ E] in
theorem solve_sub (φ : E) (f f' : E →L[ℝ] ℝ) : M.solve φ (f - f') = M.solve φ f - M.solve φ f' :=
  map_sub _ _ _

omit [FiniteDimensional ℝ E] in
theorem solve_smul (φ : E) (c : ℝ) (f : E →L[ℝ] ℝ) : M.solve φ (c • f) = c • M.solve φ f :=
  map_smul _ _ _

/-- The inverse of the inertia is symmetric. -/
theorem apply_solve (hφ : φ ∈ M.dom) (f f' : E →L[ℝ] ℝ) :
    f (M.solve φ f') = f' (M.solve φ f) := by
  have h1 := DFunLike.congr_fun (K_solve hφ f) (M.solve φ f')
  have h2 := DFunLike.congr_fun (K_solve hφ f') (M.solve φ f)
  rw [← h1, ← h2, M.K_symm]

/-- The accelerations during slip with normal force `N`. -/
theorem dynamics_slip (hφ : φ ∈ M.dom) (g μ : ℝ) (w : E) (v : H) (N : ℝ) :
    M.Dynamics g φ w (M.solve φ (M.free φ w) - N • M.response μ φ v)
      (-((μ * N / (M.mass * ‖v‖)) • v) -
        fderiv ℝ M.X φ (M.solve φ (M.free φ w) - N • M.response μ φ v) -
        fderiv ℝ (fderiv ℝ M.X) φ w w)
      (M.slipCoeff μ φ v * N + M.slipLoad g φ w) N (-((μ * N / ‖v‖) • v)) := by
  have hm := M.mass_pos.ne'
  refine ⟨?_, ?_, fun e ↦ ?_⟩
  · have h1 (x y z : H) : x - y - z + y + z = x := by abel
    rw [h1, smul_neg, smul_smul]
    congr 2
    field_simp
  · simp only [map_sub, map_smul, smul_eq_mul, slipCoeff, slipLoad]
    field_simp; ring
  · simp only [map_sub, map_smul, response, K_solve hφ, sub_apply, smul_apply, free_apply,
      pull_apply, smul_eq_mul, inner_neg_left, real_inner_smul_left]
    ring

/-- During slip the accelerations are determined by the normal force. -/
theorem Dynamics.eq_of_slip (hφ : φ ∈ M.dom) (h : M.Dynamics g φ w a aₜ aₙ N F)
    (hF : F = -((μ * N / ‖v‖) • v)) : a = M.solve φ (M.free φ w) - N • M.response μ φ v ∧
      aₜ = -((μ * N / (M.mass * ‖v‖)) • v) - fderiv ℝ M.X φ a - fderiv ℝ (fderiv ℝ M.X) φ w w ∧
      aₙ = M.slipCoeff μ φ v * N + M.slipLoad g φ w := by
  subst hF
  have h' := M.dynamics_slip hφ g μ w v N
  have ha : a = M.solve φ (M.free φ w) - N • M.response μ φ v := by
    apply K_injective hφ
    ext e
    linarith [h.shape e, h'.shape e]
  refine ⟨ha, ?_, ?_⟩
  · have h1 := h.tangential.trans h'.tangential.symm
    have h2 := smul_right_injective H M.mass_pos.ne' h1
    rw [← ha] at h2
    exact add_right_cancel (add_right_cancel h2)
  · have h1 := h.normal.trans h'.normal.symm
    have h2 := mul_left_cancel₀ M.mass_pos.ne' h1
    rw [← ha] at h2
    linarith

/-- **Painlevé paradox in space.** Consistent slip exists unless both coefficients are in the
paradoxical range. -/
theorem exists_slipContact_iff (hφ : φ ∈ M.dom) (g μ : ℝ) (w : E) (v : H) :
    (∃ a aₜ aₙ N F, M.SlipContact g μ φ w v a aₜ aₙ N F) ↔
      0 ≤ M.slipLoad g φ w ∨ 0 < M.slipCoeff μ φ v := by
  constructor
  · rintro ⟨a, aₜ, aₙ, N, F, h⟩
    by_contra! hc
    have h1 := (h.toDynamics.eq_of_slip hφ h.friction).2.2
    nlinarith [h.normal_nonneg, h.accel_nonneg]
  · intro h
    rcases le_or_gt 0 (M.slipLoad g φ w) with hb | hb
    · exact ⟨_, _, _, 0, _, dynamics_slip hφ g μ w v 0, rfl, le_rfl, by simpa using hb, by simp⟩
    · have hp := h.resolve_left hb.not_ge
      have h0 : M.slipCoeff μ φ v * (-M.slipLoad g φ w / M.slipCoeff μ φ v) +
          M.slipLoad g φ w = 0 := by
        field_simp; ring
      exact ⟨_, _, _, _, _, dynamics_slip hφ g μ w v _, rfl, (div_pos (by linarith) hp).le,
        h0.ge, by rw [h0, mul_zero]⟩

/-- `slipCoeff` as a function of the sliding direction. -/
theorem slipCoeff_eq (hφ : φ ∈ M.dom) (μ : ℝ) (v : H) : M.slipCoeff μ φ v =
    1 / M.mass + fderiv ℝ M.Y φ (M.solve φ (fderiv ℝ M.Y φ)) -
      μ * (⟪v, M.coupling φ⟫ / ‖v‖) := by
  rw [slipCoeff, response, solve_sub, solve_smul, map_sub, map_smul,
    apply_solve hφ (fderiv ℝ M.Y φ) (M.pull φ v), pull_apply, coupling, smul_eq_mul]
  ring

/-! ### Regularity -/

theorem contDiffAt_solve {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {q : G → E}
    {f : G → E →L[ℝ] ℝ} {x : G} (hx : q x ∈ M.dom) (hq : ContDiffAt ℝ 1 q x)
    (hf : ContDiffAt ℝ 1 f x) : ContDiffAt ℝ 1 (fun x ↦ M.solve (q x) (f x)) x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨e, he⟩ := K_isInvertible hx
  have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) e
  rw [he] at h1
  have h2 : ContDiffAt ℝ 1 (fun x ↦ (M.K (q x)).inverse) x :=
    ContDiffAt.comp x (g := ContinuousLinearMap.inverse) (f := fun x ↦ M.K (q x)) h1
      (((M.smooth_K _ hx).of_le (by norm_num)).comp x hq)
  exact h2.clm_apply hf

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_fderiv_X (hφ : φ ∈ M.dom) : ContDiffAt ℝ 2 (fderiv ℝ M.X) φ :=
  (M.smooth_X φ hφ).fderiv_right (by norm_num)

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_fderiv_Y (hφ : φ ∈ M.dom) : ContDiffAt ℝ 2 (fderiv ℝ M.Y) φ :=
  (M.smooth_Y φ hφ).fderiv_right (by norm_num)

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_second {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    {x : E × E} (hf : ContDiffAt ℝ 3 f x.1) :
    ContDiffAt ℝ 1 (fun x : E × E ↦ fderiv ℝ (fderiv ℝ f) x.1 x.2 x.2) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x.1 :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  exact ((h1.comp x contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd

set_option maxSynthPendingDepth 3 in
theorem contDiffAt_free {x : E × E} (hx : x.1 ∈ M.dom) :
    ContDiffAt ℝ 1 (fun x : E × E ↦ M.free x.1 x.2) x := by
  have hK1 : ContDiffAt ℝ 1 (fun x : E × E ↦ fderiv ℝ M.K x.1) x :=
    ((M.smooth_K _ hx).fderiv_right (m := 1) (by norm_num)).comp x contDiffAt_fst
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  refine fun e ↦ contDiffWithinAt_univ.2 ?_
  simp only [free_apply]
  exact ((M.smooth_Q x hx).clm_apply contDiffAt_const).sub
    ((((hK1.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).clm_apply contDiffAt_const).sub
      ((((hK1.clm_apply contDiffAt_const).clm_apply contDiffAt_snd).clm_apply
        contDiffAt_snd).div_const 2))

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_dX (hφ : φ ∈ M.dom) : ContDiffAt ℝ 1 (fderiv ℝ M.X) φ :=
  (contDiffAt_fderiv_X hφ).of_le (by norm_num)

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_dY (hφ : φ ∈ M.dom) : ContDiffAt ℝ 1 (fderiv ℝ M.Y) φ :=
  (contDiffAt_fderiv_Y hφ).of_le (by norm_num)

theorem contDiffAt_response (μ : ℝ) {x : E × H} (hx : x.1 ∈ M.dom) (hv : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun x : E × H ↦ M.response μ x.1 x.2) x := by
  refine contDiffAt_solve hx contDiffAt_fst ?_
  have h1 := (contDiffAt_dX hx).comp x contDiffAt_fst
  have h2 := (contDiffAt_dY hx).comp x contDiffAt_fst
  have h3 : ContDiffAt ℝ 1 (fun x : E × H ↦ μ / ‖x.2‖) x :=
    contDiffAt_const.div (contDiffAt_snd.norm ℝ hv) (norm_ne_zero_iff.2 hv)
  exact h2.sub (h3.smul ((((innerSL ℝ).contDiff.contDiffAt).comp x contDiffAt_snd).clm_comp h1))

theorem contDiffAt_slipCoeff (μ : ℝ) {x : E × H} (hx : x.1 ∈ M.dom) (hv : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun x : E × H ↦ M.slipCoeff μ x.1 x.2) x :=
  contDiffAt_const.add (((contDiffAt_dY hx).comp x
    contDiffAt_fst).clm_apply (contDiffAt_response μ hx hv))

theorem contDiffAt_slipLoad (g : ℝ) {x : E × E} (hx : x.1 ∈ M.dom) :
    ContDiffAt ℝ 1 (fun x : E × E ↦ M.slipLoad g x.1 x.2) x :=
  (contDiffAt_const.sub (((contDiffAt_dY hx).comp x
    contDiffAt_fst).clm_apply (contDiffAt_solve hx contDiffAt_fst (contDiffAt_free hx)))).sub
      (contDiffAt_second (M.smooth_Y _ hx))

end Finite

end SpatialMechanism

end LeanPainleve
