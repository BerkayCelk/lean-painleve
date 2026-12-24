import LeanPainleve.SpatialMotion

/-!
# Motors against the paradox

A torque on the shape does not change `slipCoeff`, but it changes `slipLoad`. At every state some
torque makes the contact consistent. Motors in the joints produce no torque in the direction of a
rigid rotation of the mechanism; they are sufficient exactly if a vertical push at `P` changes the
shape, and not only the orientation. For a planar mechanism a feedback law keeps the normal force
constant, also through the states with `slipCoeff = 0`.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace SpatialMechanism

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The mechanism with an additional constant torque `τ`. -/
noncomputable def addTorque (M : SpatialMechanism E H) (τ : E →L[ℝ] ℝ) : SpatialMechanism E H :=
  { M with
    Q := fun x ↦ M.Q x + τ
    smooth_Q := fun x hx ↦ (M.smooth_Q x hx).add contDiffAt_const }

variable (M : SpatialMechanism E H) {g μ : ℝ} {φ w : E} {v : H}

theorem slipCoeff_addTorque (τ : E →L[ℝ] ℝ) :
    (M.addTorque τ).slipCoeff μ φ v = M.slipCoeff μ φ v := rfl

/-- Vertical acceleration of the centre of mass above `P` per unit of force; positive if `DY ≠ 0`. -/
noncomputable def mobility (φ : E) : ℝ := fderiv ℝ M.Y φ (M.solve φ (fderiv ℝ M.Y φ))

section Finite

variable [FiniteDimensional ℝ E] {M}

theorem slipLoad_addTorque (hφ : φ ∈ M.dom) (τ : E →L[ℝ] ℝ) : (M.addTorque τ).slipLoad g φ w =
    M.slipLoad g φ w - τ (M.solve φ (fderiv ℝ M.Y φ)) := by
  have h1 : (M.addTorque τ).free φ w = M.free φ w + τ := by
    ext e; simp only [free_apply, add_apply]
    change (M.Q (φ, w) + τ) e - (fderiv ℝ M.K φ w w e - fderiv ℝ M.K φ e w w / 2) = _
    rw [add_apply]; ring
  change -g - fderiv ℝ M.Y φ (M.solve φ ((M.addTorque τ).free φ w)) -
    fderiv ℝ (fderiv ℝ M.Y) φ w w = _
  rw [h1, solve_add, map_add, apply_solve hφ (fderiv ℝ M.Y φ) τ, slipLoad]
  ring

theorem mobility_pos (hφ : φ ∈ M.dom) (hY : fderiv ℝ M.Y φ ≠ 0) : 0 < M.mobility φ := by
  have h1 : M.solve φ (fderiv ℝ M.Y φ) ≠ 0 := by
    intro h
    apply hY
    rw [← K_solve hφ (fderiv ℝ M.Y φ), h, map_zero]
  have h2 := M.K_pos φ hφ _ h1
  rwa [K_solve hφ] at h2

omit [FiniteDimensional ℝ E] in
/-- In the paradoxical range the height of the centre of mass depends on the shape. -/
theorem fderiv_Y_ne_zero (hp : M.slipCoeff μ φ v ≤ 0) : fderiv ℝ M.Y φ ≠ 0 := by
  intro h
  rw [slipCoeff, h] at hp
  have := one_div_pos.2 M.mass_pos
  simp at hp
  simp at this
  linarith

/-- **Some torque always gives a consistent contact.** -/
theorem exists_torque (hφ : φ ∈ M.dom) (g μ : ℝ) (w : E) (v : H) :
    ∃ τ : E →L[ℝ] ℝ, ∃ a aₜ aₙ N F, (M.addTorque τ).SlipContact g μ φ w v a aₜ aₙ N F := by
  rcases lt_or_ge 0 (M.slipCoeff μ φ v) with hp | hp
  · exact ⟨0, (exists_slipContact_iff (M := M.addTorque 0) hφ g μ w v).2 (.inr hp)⟩
  · have hm := mobility_pos hφ (fderiv_Y_ne_zero hp)
    refine ⟨(M.slipLoad g φ w / M.mobility φ) • fderiv ℝ M.Y φ,
      (exists_slipContact_iff (M := M.addTorque _) hφ g μ w v).2 (.inl ?_)⟩
    rw [slipLoad_addTorque hφ, smul_apply, ← mobility, smul_eq_mul, div_mul_cancel₀ _ hm.ne',
      sub_self]

/-- **Motors in the joints.** Let `ρ` be the direction of a rigid rotation of the mechanism. At a
paradoxical state a torque `τ` with `τ ρ = 0` gives a consistent contact if and only if the shape
acceleration caused by a vertical force at `P` is not a multiple of `ρ`. -/
theorem exists_joint_torque_iff (hφ : φ ∈ M.dom) (hp : M.slipCoeff μ φ v ≤ 0)
    (hb : M.slipLoad g φ w < 0) (ρ : E) :
    (∃ τ : E →L[ℝ] ℝ, τ ρ = 0 ∧
      ∃ a aₜ aₙ N F, (M.addTorque τ).SlipContact g μ φ w v a aₜ aₙ N F) ↔
      ∀ c : ℝ, M.solve φ (fderiv ℝ M.Y φ) ≠ c • ρ := by
  constructor
  · rintro ⟨τ, hτ, h⟩ c hc
    rw [exists_slipContact_iff (M := M.addTorque τ) hφ, slipLoad_addTorque hφ, hc, map_smul, hτ,
      smul_zero, sub_zero, slipCoeff_addTorque] at h
    rcases h with h | h <;> linarith
  · intro h
    have h1 : M.solve φ (fderiv ℝ M.Y φ) ∉ Submodule.span ℝ {ρ} := fun h2 ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
      exact h c hc.symm
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem h1
    have hρ : f ρ = 0 := hf' (Submodule.mem_span_singleton_self ρ)
    obtain ⟨f', hf'⟩ : ∃ f' : E →L[ℝ] ℝ, ∀ x, f' x = f x := ⟨LinearMap.toContinuousLinearMap f, fun _ ↦ rfl⟩
    refine ⟨(M.slipLoad g φ w / f (M.solve φ (fderiv ℝ M.Y φ))) • f', by simp [hf', hρ],
      (exists_slipContact_iff (M := M.addTorque _) hφ g μ w v).2 (.inl ?_)⟩
    rw [slipLoad_addTorque hφ, smul_apply, hf', smul_eq_mul, div_mul_cancel₀ _ hf, sub_self]

end Finite

/-! ### Force control of a planar mechanism -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- During slip in the negative direction `slipCoeff` does not depend on the speed. -/
theorem slipCoeff_neg {M : SpatialMechanism E ℝ} {φ : E} (hφ : φ ∈ M.dom) (μ : ℝ) {v : ℝ}
    (hv : v < 0) : M.slipCoeff μ φ v = M.slipCoeff μ φ (-1) := by
  rw [slipCoeff_eq hφ, slipCoeff_eq hφ, norm_eq_abs, norm_eq_abs, abs_of_neg hv]
  have h0 := hv.ne
  simp
  field_simp
  ring

/-- A planar mechanism with a feedback torque that depends on the shape and its velocity. The torque
keeps the normal force at the value `N₀` while `P` slides in the negative direction. -/
noncomputable def forceControl (M : SpatialMechanism E ℝ) (g μ N₀ : ℝ) : SpatialMechanism E ℝ :=
  { M with
    dom := {φ | φ ∈ M.dom ∧ fderiv ℝ M.Y φ ≠ 0}
    isOpen_dom := by
      refine isOpen_iff_mem_nhds.2 fun φ hφ ↦ ?_
      filter_upwards [M.isOpen_dom.mem_nhds hφ.1,
        (contDiffAt_dY hφ.1).continuousAt.eventually_ne hφ.2] with x h1 h2 using ⟨h1, h2⟩
    smooth_X := fun φ hφ ↦ M.smooth_X φ hφ.1
    smooth_Y := fun φ hφ ↦ M.smooth_Y φ hφ.1
    smooth_K := fun φ hφ ↦ M.smooth_K φ hφ.1
    K_pos := fun φ hφ ↦ M.K_pos φ hφ.1
    Q := fun x ↦ M.Q x + ((M.slipLoad g x.1 x.2 + M.slipCoeff μ x.1 (-1) * N₀) / M.mobility x.1) •
      fderiv ℝ M.Y x.1
    smooth_Q := fun x hx ↦ by
      have h1 : ContDiffAt ℝ 1 (fun x : E × E ↦ fderiv ℝ M.Y x.1) x :=
        (contDiffAt_dY hx.1).comp x contDiffAt_fst
      have h2 : ContDiffAt ℝ 1 (fun x : E × E ↦ M.mobility x.1) x :=
        h1.clm_apply (contDiffAt_solve hx.1 contDiffAt_fst h1)
      have h3 : ContDiffAt ℝ 1 (fun x : E × E ↦ M.slipCoeff μ x.1 (-1)) x :=
        ContDiffAt.comp (g := fun q : E × ℝ ↦ M.slipCoeff μ q.1 q.2)
          (f := fun x : E × E ↦ (x.1, (-1 : ℝ))) x
          (contDiffAt_slipCoeff (x := (x.1, (-1 : ℝ))) μ hx.1 (by norm_num))
          (contDiffAt_fst.prodMk contDiffAt_const)
      exact (M.smooth_Q x hx.1).add ((((contDiffAt_slipLoad g hx.1).add
        (h3.mul contDiffAt_const)).div h2 (mobility_pos hx.1 hx.2).ne').smul h1) }

variable {M : SpatialMechanism E ℝ} {g μ N₀ v : ℝ} {φ w : E}

theorem slipLoad_forceControl (hφ : φ ∈ (M.forceControl g μ N₀).dom) :
    (M.forceControl g μ N₀).slipLoad g φ w = -(M.slipCoeff μ φ (-1) * N₀) := by
  have h : (M.forceControl g μ N₀).slipLoad g φ w =
      (M.addTorque (((M.slipLoad g φ w + M.slipCoeff μ φ (-1) * N₀) / M.mobility φ) •
        fderiv ℝ M.Y φ)).slipLoad g φ w := rfl
  rw [h, slipLoad_addTorque hφ.1, smul_apply, ← mobility, smul_eq_mul,
    div_mul_cancel₀ _ (mobility_pos hφ.1 hφ.2).ne']
  ring

theorem slipCoeff_forceControl (hφ : φ ∈ (M.forceControl g μ N₀).dom) (hv : v < 0) :
    (M.forceControl g μ N₀).slipCoeff μ φ v = M.slipCoeff μ φ (-1) :=
  slipCoeff_neg hφ.1 μ hv

/-- **Force control removes the paradox and the singularity.** From every state, also in and at the
boundary of the paradoxical range, a slip motion with constant normal force `N₀` starts. -/
theorem exists_forceControl_slipMotion (hφ : φ ∈ (M.forceControl g μ N₀).dom) (hv : v < 0)
    (hN : 0 ≤ N₀) (w : E) :
    ∃ (ε : ℝ) (φ' w' : ℝ → E) (v' : ℝ → ℝ), 0 < ε ∧
      (M.forceControl g μ N₀).SlipMotion g μ φ' w' v' (fun _ ↦ N₀) 0 ε ∧
      Tendsto (fun t ↦ ((φ' t, w' t), v' t)) (𝓝[>] 0) (𝓝 ((φ, w), v)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hV : ContDiffAt ℝ 1 (fun x ↦ (M.forceControl g μ N₀).drift x -
      N₀ • (M.forceControl g μ N₀).kick μ x) ((φ, w), v) :=
    (contDiffAt_drift (x := ((φ, w), v)) hφ).sub
      ((contDiffAt_kick (x := ((φ, w), v)) μ hφ hv.ne).const_smul N₀)
  obtain ⟨x, hx0, ε, hε, hx⟩ :=
    hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hc : ContinuousAt x 0 := (hx 0 ⟨by simpa using hε, by simpa using hε⟩).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (x t).1.1 ∈ (M.forceControl g μ N₀).dom ∧ (x t).2 < 0 := by
    have h1 : ContinuousAt (fun t ↦ (x t).1.1) 0 := hc.fst.fst
    have h2 : ContinuousAt (fun t ↦ (x t).2) 0 := hc.snd
    refine (h1.eventually_mem ((M.forceControl g μ N₀).isOpen_dom.mem_nhds (by rw [hx0]; exact hφ))).and
      (h2.eventually_lt_const (by dsimp only; rw [hx0]; exact hv))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min ε δ, fun t ↦ (x t).1.1, fun t ↦ (x t).1.2, fun t ↦ (x t).2, lt_min hε hδ,
    slipMotion_of_solution fun t ht ↦ ?_, ?_⟩
  · have h1 := hball t (by
      rw [mem_ball_zero_iff, norm_eq_abs, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_right _ _))
    refine ⟨⟨h1.1, h1.2.ne⟩, hN, ?_, hx t ⟨by linarith [ht.1], ?_⟩⟩
    · rw [slipLoad_forceControl h1.1, slipCoeff_forceControl h1.1 h1.2]; ring
    · simpa using ht.2.trans_le (min_le_left _ _)
  · have h1 := hc.tendsto
    rw [hx0] at h1
    exact h1.mono_left nhdsWithin_le_nhds

/-- The controlled normal force is the only one that keeps `P` on the floor, except at
`slipCoeff = 0`. -/
theorem forceControl_unique (hφ : φ ∈ (M.forceControl g μ N₀).dom) (hv : v < 0)
    (hp : M.slipCoeff μ φ (-1) ≠ 0) {a : E} {aₜ N F : ℝ}
    (h : (M.forceControl g μ N₀).SlipContact g μ φ w v a aₜ 0 N F) : N = N₀ := by
  have h1 := (h.toDynamics.eq_of_slip hφ h.friction).2.2
  rw [slipLoad_forceControl hφ, slipCoeff_forceControl hφ hv] at h1
  have h2 : M.slipCoeff μ φ (-1) * (N - N₀) = 0 := by linarith
  linarith [(mul_eq_zero.1 h2).resolve_left hp]

end SpatialMechanism

end LeanPainleve
