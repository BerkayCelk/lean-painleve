import LeanPainleve.RigidBody

/-!
# Diverging contact force of a rigid body in space

The analogue of `SpatialMotion` for a rigid body, without coordinates for its orientation. The state is
`((n, ω), v)` in the body frame. If `turnRate` is positive at a singular state, every slip motion that
starts close to it with `slipCoeff > 0` has a normal force that tends to infinity in finite time.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace RigidBody

variable (B : RigidBody) {g μ : ℝ}

/-- Rate at which `slipCoeff` falls per unit of normal force, because this force turns the sliding
direction. -/
noncomputable def turnRate (μ : ℝ) (n v : V3) : ℝ :=
  μ / ‖v‖ * ⟪B.resp (n - (μ / ‖v‖) • v), B.resp n - (⟪v, B.resp n⟫ / ‖v‖ ^ 2) • v⟫

/-- Velocity of the state `((n, ω), v)` during slip without contact force. -/
noncomputable def drift (g : ℝ) (x : (V3 × V3) × V3) : (V3 × V3) × V3 :=
  ((x.1.1 ×₃ x.1.2, B.freeSpin x.1.2), B.freeAccel g x.1.1 x.1.2 + x.2 ×₃ x.1.2)

/-- Change of the velocity of the state per unit of normal force, up to sign. -/
noncomputable def kick (μ : ℝ) (x : (V3 × V3) × V3) : (V3 × V3) × V3 :=
  ((0, B.J.symm (B.d ×₃ (x.1.1 - (μ / ‖x.2‖) • x.2))), -B.resp (x.1.1 - (μ / ‖x.2‖) • x.2))

variable {x : (V3 × V3) × V3}

theorem contDiffAt_freeSpin : ContDiffAt ℝ 1 (fun x : (V3 × V3) × V3 ↦ B.freeSpin x.1.2) x :=
  (B.J.symm.contDiff.contDiffAt.comp x
    (contDiff_cross contDiffAt_fst.snd (B.J.contDiff.contDiffAt.comp x contDiffAt_fst.snd))).neg

theorem contDiffAt_freeAccel (g : ℝ) :
    ContDiffAt ℝ 1 (fun x : (V3 × V3) × V3 ↦ B.freeAccel g x.1.1 x.1.2) x := by
  have h1 : ContDiffAt ℝ 1 (fun x : (V3 × V3) × V3 ↦ x.1.2) x := contDiffAt_fst.snd
  have h2 : ContDiffAt ℝ 1 (fun x : (V3 × V3) × V3 ↦ -(g • x.1.1)) x :=
    (contDiffAt_fst.fst.const_smul g).neg
  have h3 : ContDiffAt ℝ 1 (fun x : (V3 × V3) × V3 ↦ B.freeSpin x.1.2 ×₃ B.d) x :=
    contDiff_cross B.contDiffAt_freeSpin contDiffAt_const
  have h4 : ContDiffAt ℝ 1 (fun x : (V3 × V3) × V3 ↦ x.1.2 ×₃ (x.1.2 ×₃ B.d)) x :=
    contDiff_cross h1 (contDiff_cross h1 contDiffAt_const)
  exact (h2.sub h3).sub h4

theorem contDiffAt_drift (g : ℝ) : ContDiffAt ℝ 1 (B.drift g) x :=
  ((contDiff_cross contDiffAt_fst.fst contDiffAt_fst.snd).prodMk B.contDiffAt_freeSpin).prodMk
    ((B.contDiffAt_freeAccel g).add (contDiff_cross contDiffAt_snd contDiffAt_fst.snd))

theorem contDiffAt_load (g : ℝ) :
    ContDiffAt ℝ 1 (fun x : (V3 × V3) × V3 ↦ B.slipLoad g x.1.1 x.1.2) x :=
  contDiffAt_fst.fst.inner ℝ (B.contDiffAt_freeAccel g)

theorem contDiffAt_direction (μ : ℝ) (hv : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun x : (V3 × V3) × V3 ↦ x.1.1 - (μ / ‖x.2‖) • x.2) x :=
  contDiffAt_fst.fst.sub ((contDiffAt_const.div (contDiffAt_snd.norm ℝ hv)
    (norm_ne_zero_iff.2 hv)).smul contDiffAt_snd)

theorem contDiffAt_kick (μ : ℝ) (hv : x.2 ≠ 0) : ContDiffAt ℝ 1 (B.kick μ) x := by
  have h := contDiffAt_direction μ hv
  exact (contDiffAt_const.prodMk (B.J.symm.contDiff.contDiffAt.comp x
    (contDiff_cross contDiffAt_const h))).prodMk (B.resp.contDiff.contDiffAt.comp x h).neg

theorem contDiffAt_coeff (μ : ℝ) (hv : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun x : (V3 × V3) × V3 ↦ B.slipCoeff μ x.1.1 x.2) x :=
  contDiffAt_fst.fst.inner ℝ (B.resp.contDiff.contDiffAt.comp x (contDiffAt_direction μ hv))

theorem slipCoeff_eq (μ : ℝ) (n v : V3) :
    B.slipCoeff μ n v = ⟪n, B.resp n⟫ - μ * (⟪v, B.resp n⟫ / ‖v‖) := by
  rw [slipCoeff, map_sub, map_smul, inner_sub_right, real_inner_smul_right, ← B.resp_symm n v,
    real_inner_comm v (B.resp n)]
  ring

/-- `slipCoeff` along the change of the state caused by the contact force. -/
theorem hasDerivAt_coeff_kick (μ : ℝ) {n ω v : V3} (hv : v ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ B.slipCoeff μ (((n, ω), v) + s • B.kick μ ((n, ω), v)).1.1
      (((n, ω), v) + s • B.kick μ ((n, ω), v)).2) (B.turnRate μ n v) 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = -B.resp (n - (μ / ‖v‖) • v) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = B.resp n := ⟨_, rfl⟩
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hl : HasDerivAt (fun s : ℝ ↦ v + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  have h0 : v + (0 : ℝ) • u = v := by simp
  have h1 : HasDerivAt (fun s : ℝ ↦ ⟪v + s • u, c⟫) ⟪u, c⟫ 0 := by
    simpa using hl.inner ℝ (hasDerivAt_const (0 : ℝ) c)
  have h2 : HasDerivAt (fun s : ℝ ↦ ‖v + s • u‖) (⟪v, u⟫ / ‖v‖) 0 := by
    have h3 : HasDerivAt (fun s : ℝ ↦ √(‖v + s • u‖ ^ 2)) (2 * ⟪v, u⟫ / (2 * ‖v‖)) 0 := by
      have h4 := hl.norm_sq
      rw [h0] at h4
      have h5 := h4.sqrt (by rw [h0]; positivity)
      rwa [h0, sqrt_sq (norm_nonneg v)] at h5
    refine (h3.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · exact (sqrt_sq (norm_nonneg _)).symm
    · field_simp
  have h3 := ((h1.fun_div h2 (by rw [h0]; exact hn)).const_mul μ).const_sub ⟪n, c⟫
  rw [h0] at h3
  refine (h3.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · have h4 : (((n, ω), v) + s • B.kick μ ((n, ω), v)).1.1 = n := by simp [kick]
    have h5 : (((n, ω), v) + s • B.kick μ ((n, ω), v)).2 = v + s • u := by rw [hu]; rfl
    dsimp only
    rw [h4, h5, slipCoeff_eq, ← hc]
  · have h4 : B.resp (n - (μ / ‖v‖) • v) = -u := by rw [hu, neg_neg]
    rw [turnRate, h4, ← hc, inner_neg_left, inner_sub_right, real_inner_smul_right,
      real_inner_comm v u]
    field_simp

theorem fderiv_coeff_kick (μ : ℝ) (hv : x.2 ≠ 0) :
    fderiv ℝ (fun x : (V3 × V3) × V3 ↦ B.slipCoeff μ x.1.1 x.2) x (B.kick μ x) =
      B.turnRate μ x.1.1 x.2 := by
  obtain ⟨⟨n, ω⟩, v⟩ := x
  have hl : HasDerivAt (fun s : ℝ ↦ ((n, ω), v) + s • B.kick μ ((n, ω), v))
      (B.kick μ ((n, ω), v)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (B.kick μ ((n, ω), v))).const_add ((n, ω), v)
  have h0 : ((n, ω), v) + (0 : ℝ) • B.kick μ ((n, ω), v) = ((n, ω), v) := by simp
  have hf := ((B.contDiffAt_coeff (x := ((n, ω), v)) μ hv).differentiableAt (by norm_num)).hasFDerivAt
  rw [← h0] at hf
  have h1 := hf.comp_hasDerivAt (0 : ℝ) hl
  rw [h0] at h1
  exact h1.unique (B.hasDerivAt_coeff_kick μ hv)

variable {B}

/-- A solution of the reduced equation that starts with a unit normal and a horizontal velocity is a
slip motion. -/
theorem slipMotion_of_solution {X : ℝ → (V3 × V3) × V3} {N : ℝ → ℝ} {T : ℝ} {x₁ : (V3 × V3) × V3}
    (h1 : ⟪x₁.1.1, x₁.1.1⟫ = 1) (h2 : ⟪x₁.1.1, x₁.2⟫ = 0) (h0 : Tendsto X (𝓝[>] 0) (𝓝 x₁))
    (hX : ∀ t ∈ Ioo 0 T, (X t).2 ≠ 0 ∧ 0 ≤ N t ∧
      B.slipCoeff μ (X t).1.1 (X t).2 * N t + B.slipLoad g (X t).1.1 (X t).1.2 = 0 ∧
      HasDerivAt X (B.drift g (X t) - N t • B.kick μ (X t)) t) :
    B.SlipMotion g μ (fun t ↦ (X t).1.1) (fun t ↦ (X t).1.2) (fun t ↦ (X t).2) N 0 T := by
  have dn (t) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun t ↦ (X t).1.1) ((X t).1.1 ×₃ (X t).1.2) t := by
    have := ((ContinuousLinearMap.fst ℝ V3 V3).comp
      (ContinuousLinearMap.fst ℝ (V3 × V3) V3)).hasFDerivAt.comp_hasDerivAt t (hX t ht).2.2.2
    exact this.congr_deriv (by simp [drift, kick])
  have dω (t) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun t ↦ (X t).1.2)
      (B.freeSpin (X t).1.2 - B.J.symm (B.d ×₃ slipForce μ (N t) (X t).1.1 (X t).2)) t := by
    have := ((ContinuousLinearMap.snd ℝ V3 V3).comp
      (ContinuousLinearMap.fst ℝ (V3 × V3) V3)).hasFDerivAt.comp_hasDerivAt t (hX t ht).2.2.2
    exact this.congr_deriv (by simp [drift, kick, slipForce, cross_smul_right])
  have dv (t) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun t ↦ (X t).2)
      (B.resp (slipForce μ (N t) (X t).1.1 (X t).2) + B.freeAccel g (X t).1.1 (X t).1.2 +
        (X t).2 ×₃ (X t).1.2) t := by
    have := (ContinuousLinearMap.snd ℝ (V3 × V3) V3).hasFDerivAt.comp_hasDerivAt t (hX t ht).2.2.2
    refine this.congr_deriv ?_
    simp only [drift, kick, slipForce, ContinuousLinearMap.coe_snd', Prod.snd_sub, Prod.smul_snd,
      smul_neg, map_smul]
    abel
  have hdyn (t) := B.dynamics_iff (g := g) (n := (X t).1.1) (ω := (X t).1.2)
    (R := slipForce μ (N t) (X t).1.1 (X t).2) |>.2 ⟨rfl, rfl⟩
  have hA (t) (ht : t ∈ Ioo 0 T) : ⟪(X t).1.1, B.resp (slipForce μ (N t) (X t).1.1 (X t).2) +
      B.freeAccel g (X t).1.1 (X t).1.2⟫ = 0 := by
    rw [B.inner_accel (hdyn t)]; exact (hX t ht).2.2.1
  -- a function with derivative zero keeps its initial value
  have hconst {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t)
      (hf0 : Tendsto f (𝓝[>] 0) (𝓝 c)) (t) (ht : t ∈ Ioo 0 T) : f t = c := by
    have h3 : ∀ s ∈ Ioo 0 T, f s = f t := fun s hs ↦
      (convex_Ioo 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun u hu ↦ (hf u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ by
          rw [fderivWithin_of_isOpen isOpen_Ioo hu]
          ext; simp [(hf u hu).deriv]) hs ht
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hf0
    filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with s hs using (h3 s hs).symm
  have hn0 : Tendsto (fun t ↦ (X t).1.1) (𝓝[>] 0) (𝓝 x₁.1.1) :=
    (continuous_fst.fst.tendsto x₁).comp h0
  have hv0 : Tendsto (fun t ↦ (X t).2) (𝓝[>] 0) (𝓝 x₁.2) := (continuous_snd.tendsto x₁).comp h0
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ (hX t ht).1, dn, fun t ht ↦
    ⟨_, _, dω t ht, dv t ht, ⟨hdyn t, (hX t ht).2.1, (hA t ht).ge, by rw [hA t ht, mul_zero]⟩,
      hA t ht⟩⟩
  · refine hconst (f := fun t ↦ ⟪(X t).1.1, (X t).1.1⟫) (fun s hs ↦ ?_) (by
      have := hn0.inner (𝕜 := ℝ) hn0; rwa [h1] at this) t ht
    refine ((dn s hs).inner ℝ (dn s hs)).congr_deriv ?_
    rw [real_inner_comm (X s).1.1, inner_cross_self_left]; simp
  · refine hconst (f := fun t ↦ ⟪(X t).1.1, (X t).2⟫) (fun s hs ↦ ?_) (by
      have := hn0.inner (𝕜 := ℝ) hv0; rwa [h2] at this) t ht
    refine ((dn s hs).inner ℝ (dv s hs)).congr_deriv ?_
    rw [inner_add_right, hA s hs, real_inner_comm (X s).2, inner_cross_swap (X s).2]
    ring

/-- The state of a slip motion solves the reduced equation. -/
theorem SlipMotion.hasDerivAt_state {n ω v : ℝ → V3} {N : ℝ → ℝ} {t₀ T t : ℝ}
    (h : B.SlipMotion g μ n ω v N t₀ T) (ht : t ∈ Ioo t₀ T) :
    B.slipCoeff μ (n t) (v t) * N t + B.slipLoad g (n t) (ω t) = 0 ∧
      HasDerivAt (fun t ↦ ((n t, ω t), v t))
        (B.drift g ((n t, ω t), v t) - N t • B.kick μ ((n t, ω t), v t)) t := by
  obtain ⟨α, A, hω, hv, hc, hA⟩ := h.contact t ht
  obtain ⟨h1, h2⟩ := B.dynamics_iff.1 hc.toDynamics
  refine ⟨by rw [← B.inner_accel hc.toDynamics, hA],
    (((h.normal t ht).prodMk hω).prodMk hv).congr_deriv ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [drift, kick]
  · rw [h1]; simp [drift, kick, slipForce, cross_smul_right]
  · rw [h2]
    simp only [drift, kick, slipForce, Prod.snd_sub, Prod.smul_snd, smul_neg, map_smul]
    abel

/-- **The force of a rigid body in space diverges for an open set of states.** Let `slipCoeff = 0`,
`slipLoad < 0` and `turnRate > 0` at a state. From every state close to it with unit normal, horizontal
velocity and `slipCoeff > 0` a slip motion starts whose normal force `N` tends to infinity after a
short time `T`, like `1 / √(T - t)`. -/
theorem exists_diverging_slipMotion {n ω v : V3} (hv : v ≠ 0) (hp : B.slipCoeff μ n v = 0)
    (hb : B.slipLoad g n ω < 0) (hturn : 0 < B.turnRate μ n v) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 ((n, ω), v), ∀ x ∈ V, ⟪x.1.1, x.1.1⟫ = 1 → ⟪x.1.1, x.2⟫ = 0 →
      0 < B.slipCoeff μ x.1.1 x.2 →
      ∃ (n' ω' v' : ℝ → V3) (N : ℝ → ℝ) (T : ℝ) (y : (V3 × V3) × V3), 0 < T ∧ T ≤ ε ∧
        B.SlipMotion g μ n' ω' v' N 0 T ∧
        Tendsto (fun t ↦ ((n' t, ω' t), v' t)) (𝓝[>] 0) (𝓝 x) ∧
        Tendsto (fun t ↦ ((n' t, ω' t), v' t)) (𝓝[<] T) (𝓝 y) ∧
        y.2 ≠ 0 ∧ B.slipCoeff μ y.1.1 y.2 = 0 ∧ B.slipLoad g y.1.1 y.1.2 < 0 ∧
        0 < B.turnRate μ y.1.1 y.2 ∧ Tendsto N (𝓝[<] T) atTop ∧ Tendsto (fun t ↦ N t * √(T - t)) (𝓝[<] T)
          (𝓝 √(-B.slipLoad g y.1.1 y.1.2 / (2 * B.turnRate μ y.1.1 y.2))) := by
  have hκ : ContinuousAt (fun x : (V3 × V3) × V3 ↦ B.turnRate μ x.1.1 x.2) ((n, ω), v) := by
    have h1 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    unfold turnRate
    fun_prop (disch := simpa using h1)
  have hU : {x : (V3 × V3) × V3 | x.2 ≠ 0 ∧ 0 < B.turnRate μ x.1.1 x.2} ∈ 𝓝 ((n, ω), v) :=
    ((continuous_snd.tendsto ((n, ω), v)).eventually_ne hv).and (hκ.eventually_const_lt hturn)
  obtain ⟨V, hV, key⟩ := exists_transversal_motion (x₀ := ((n, ω), v)) (B.contDiffAt_coeff μ hv)
    (B.contDiffAt_load g) (B.contDiffAt_drift g) (B.contDiffAt_kick μ hv) hp hb
    (by rw [B.fderiv_coeff_kick μ hv]; exact hturn) hU hε
  refine ⟨V, hV, fun x hx h1 h2 hpx ↦ ?_⟩
  obtain ⟨T, X, N, y, hT, hTε, hX, h0, h3, hy, h4, h5, h6, h7⟩ := key x hx hpx
  rw [B.fderiv_coeff_kick μ hy.1] at h7
  exact ⟨fun t ↦ (X t).1.1, fun t ↦ (X t).1.2, fun t ↦ (X t).2, N, T, y, hT, hTε,
    slipMotion_of_solution h1 h2 h0 fun t ht ↦
      ⟨(hX t ht).1.1, (hX t ht).2.2.1.le, (hX t ht).2.2.2.1, (hX t ht).2.2.2.2⟩,
    h0, h3, hy.1, h4, h5, hy.2, h6, h7⟩

/-- The starting states of `exists_diverging_slipMotion` exist arbitrarily close to the singular
state. -/
theorem frequently_start {n v : V3} (hn : ⟪n, n⟫ = 1) (hnv : ⟪n, v⟫ = 0) (hv : v ≠ 0)
    (hp : B.slipCoeff μ n v = 0) (hturn : 0 < B.turnRate μ n v) (ω : V3) :
    ∃ᶠ x in 𝓝 ((n, ω), v), ⟪x.1.1, x.1.1⟫ = 1 ∧ ⟪x.1.1, x.2⟫ = 0 ∧
      0 < B.slipCoeff μ x.1.1 x.2 := by
  have h1 := B.hasDerivAt_coeff_kick (ω := ω) (n := n) μ hv
  have h0 : ((n, ω), v) + (0 : ℝ) • B.kick μ ((n, ω), v) = ((n, ω), v) := by simp
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < B.slipCoeff μ (((n, ω), v) + s • B.kick μ ((n, ω), v)).1.1
      (((n, ω), v) + s • B.kick μ ((n, ω), v)).2 := by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsGT_le_nhdsNE 0)
    filter_upwards [h3.eventually_const_lt hturn, self_mem_nhdsWithin] with s h4 h5
    have h5 : 0 < s := h5
    rw [slope_def_field] at h4
    simp only [h0, hp, sub_zero] at h4
    exact (div_pos_iff_of_pos_right h5).1 h4
  have h6 : Tendsto (fun s : ℝ ↦ ((n, ω), v) + s • B.kick μ ((n, ω), v)) (𝓝[>] 0)
      (𝓝 ((n, ω), v)) := by
    have : Continuous fun s : ℝ ↦ ((n, ω), v) + s • B.kick μ ((n, ω), v) := by fun_prop
    have := this.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h6.frequently (h2.mono fun s hs ↦ ⟨?_, ?_, hs⟩).frequently
  · simpa [kick] using hn
  · have h7 : ⟪n, B.resp (n - (μ / ‖v‖) • v)⟫ = 0 := hp
    have h8 : ⟪n, v + s • -B.resp (n - (μ / ‖v‖) • v)⟫ = 0 := by
      rw [inner_add_right, real_inner_smul_right, inner_neg_right, h7, hnv]; simp
    have h9 : (((n, ω), v) + s • B.kick μ ((n, ω), v)).1.1 = n := by simp [kick]
    rw [h9]; exact h8

/-- **Repelling states.** If `turnRate` is negative, no slip motion with `slipCoeff > 0` tends to the
state in finite time. -/
theorem SlipMotion.not_tendsto {n ω v : V3} (hv : v ≠ 0) (hp : B.slipCoeff μ n v = 0)
    (hb : B.slipLoad g n ω < 0) (hturn : B.turnRate μ n v < 0) {n' ω' v' : ℝ → V3} {N : ℝ → ℝ}
    {t₀ T : ℝ} (hT : t₀ < T) (h : B.SlipMotion g μ n' ω' v' N t₀ T)
    (hpos : ∀ t ∈ Ioo t₀ T, 0 < B.slipCoeff μ (n' t) (v' t)) :
    ¬ Tendsto (fun t ↦ ((n' t, ω' t), v' t)) (𝓝[<] T) (𝓝 ((n, ω), v)) :=
  not_tendsto_of_neg (P := fun x : (V3 × V3) × V3 ↦ B.slipCoeff μ x.1.1 x.2)
    (b := fun x ↦ B.slipLoad g x.1.1 x.1.2) (x₀ := ((n, ω), v)) (B.contDiffAt_coeff μ hv)
    (B.contDiffAt_load g).continuousAt (B.contDiffAt_drift g).continuousAt
    (B.contDiffAt_kick μ hv).continuousAt hp hb
    (by rw [B.fderiv_coeff_kick μ hv]; exact hturn) hT
    fun t ht ↦ ⟨hpos t ht, h.hasDerivAt_state ht⟩

end RigidBody

end LeanPainleve
