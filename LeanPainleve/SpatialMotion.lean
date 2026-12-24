import LeanPainleve.SpatialMechanism

/-!
# Diverging contact force in space

In the plane a slip motion can reach `slipCoeff = 0` with a diverging force only through the special
states with `slipLoad = 0`. In space the contact force also turns the sliding direction. If `turnRate`
is positive at a state with `slipCoeff = 0 > slipLoad`, all slip motions that start close to this state
with `slipCoeff > 0` reach the set `slipCoeff = 0` in finite time, and the force grows like
`1 / √(T - t)`. If `turnRate` is negative, no slip motion with `slipCoeff > 0` tends to this state.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace SpatialMechanism

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Slip motion during the time interval `(t₀, T)`: `P` stays on the floor and slides with velocity
`v ≠ 0`, and at every instant the accelerations are the derivatives of the velocities and satisfy the
dynamics and the contact conditions with normal acceleration `0`. -/
structure SlipMotion (M : SpatialMechanism E H) (g μ : ℝ) (φ w : ℝ → E) (v : ℝ → H) (N : ℝ → ℝ)
    (t₀ T : ℝ) : Prop where
  mem_dom : ∀ t ∈ Ioo t₀ T, φ t ∈ M.dom
  shape : ∀ t ∈ Ioo t₀ T, HasDerivAt φ (w t) t
  sliding : ∀ t ∈ Ioo t₀ T, v t ≠ 0
  contact : ∀ t ∈ Ioo t₀ T, ∃ a aₜ F, HasDerivAt w a t ∧ HasDerivAt v aₜ t ∧
    M.SlipContact g μ (φ t) (w t) (v t) a aₜ 0 (N t) F

/-- Velocity of the state `((φ, w), v)` during slip without contact force. -/
noncomputable def drift (M : SpatialMechanism E H) (x : (E × E) × H) : (E × E) × H :=
  ((x.1.2, M.solve x.1.1 (M.free x.1.1 x.1.2)),
    -fderiv ℝ M.X x.1.1 (M.solve x.1.1 (M.free x.1.1 x.1.2)) -
      fderiv ℝ (fderiv ℝ M.X) x.1.1 x.1.2 x.1.2)

/-- Change of the velocity of the state per unit of normal force, up to sign. -/
noncomputable def kick (M : SpatialMechanism E H) (μ : ℝ) (x : (E × E) × H) : (E × E) × H :=
  ((0, M.response μ x.1.1 x.2),
    (μ / (M.mass * ‖x.2‖)) • x.2 - fderiv ℝ M.X x.1.1 (M.response μ x.1.1 x.2))

variable [FiniteDimensional ℝ E] {M : SpatialMechanism E H} {g μ : ℝ}

theorem contDiffAt_drift {x : (E × E) × H} (hx : x.1.1 ∈ M.dom) : ContDiffAt ℝ 1 M.drift x := by
  have h1 : ContDiffAt ℝ 1 (fun x : (E × E) × H ↦ M.solve x.1.1 (M.free x.1.1 x.1.2)) x :=
    (contDiffAt_solve (q := Prod.fst) hx contDiffAt_fst (contDiffAt_free hx)).comp x
      contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun x : (E × E) × H ↦ fderiv ℝ M.X x.1.1) x :=
    (contDiffAt_dX hx).comp x contDiffAt_fst.fst
  exact (contDiffAt_fst.snd.prodMk h1).prodMk ((h2.clm_apply h1).neg.sub
    ((contDiffAt_second (M.smooth_X _ hx)).comp x contDiffAt_fst))

theorem contDiffAt_kick (μ : ℝ) {x : (E × E) × H} (hx : x.1.1 ∈ M.dom) (hv : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (M.kick μ) x := by
  have h0 : ContDiffAt ℝ 1 (fun x : (E × E) × H ↦ (x.1.1, x.2)) x :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have h1 : ContDiffAt ℝ 1 (fun x : (E × E) × H ↦ M.response μ x.1.1 x.2) x :=
    ContDiffAt.comp (g := fun q : E × H ↦ M.response μ q.1 q.2) x
      (contDiffAt_response (x := (x.1.1, x.2)) μ hx hv) h0
  have h2 : ContDiffAt ℝ 1 (fun x : (E × E) × H ↦ fderiv ℝ M.X x.1.1) x :=
    (contDiffAt_dX hx).comp x contDiffAt_fst.fst
  have h3 : ContDiffAt ℝ 1 (fun x : (E × E) × H ↦ μ / (M.mass * ‖x.2‖)) x :=
    contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_snd.norm ℝ hv))
      (mul_ne_zero M.mass_pos.ne' (norm_ne_zero_iff.2 hv))
  exact (contDiffAt_const.prodMk h1).prodMk ((h3.smul contDiffAt_snd).sub (h2.clm_apply h1))

theorem contDiffAt_slipCoeff_state (μ : ℝ) {x : (E × E) × H} (hx : x.1.1 ∈ M.dom)
    (hv : x.2 ≠ 0) : ContDiffAt ℝ 1 (fun x : (E × E) × H ↦ M.slipCoeff μ x.1.1 x.2) x := by
  have h0 : ContDiffAt ℝ 1 (fun x : (E × E) × H ↦ (x.1.1, x.2)) x :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have h1 := contDiffAt_slipCoeff (x := (x.1.1, x.2)) μ hx hv
  exact ContDiffAt.comp (g := fun q : E × H ↦ M.slipCoeff μ q.1 q.2)
    (f := fun x : (E × E) × H ↦ (x.1.1, x.2)) x h1 h0

theorem contDiffAt_slipLoad_state (g : ℝ) {x : (E × E) × H} (hx : x.1.1 ∈ M.dom) :
    ContDiffAt ℝ 1 (fun x : (E × E) × H ↦ M.slipLoad g x.1.1 x.1.2) x :=
  (contDiffAt_slipLoad g hx).comp x contDiffAt_fst

/-- `turnRate` is the derivative of `slipCoeff` along the change of the state caused by the contact
force. -/
theorem fderiv_slipCoeff_kick (μ : ℝ) {x : (E × E) × H} (hx : x.1.1 ∈ M.dom) (hv : x.2 ≠ 0) :
    fderiv ℝ (fun x : (E × E) × H ↦ M.slipCoeff μ x.1.1 x.2) x (M.kick μ x) =
      M.turnRate μ x.1.1 x.2 := by
  obtain ⟨⟨φ, w⟩, v⟩ := x
  dsimp only at hx hv ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = (μ / (M.mass * ‖v‖)) • v - fderiv ℝ M.X φ (M.response μ φ v) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = M.coupling φ := ⟨_, rfl⟩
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
  have h3 := (h1.fun_div h2 (by rw [h0]; exact hn)).const_mul μ
  have h4 := h3.const_sub (1 / M.mass + fderiv ℝ M.Y φ (M.solve φ (fderiv ℝ M.Y φ)))
  rw [h0] at h4
  -- the derivative along the kick
  have hk : M.kick μ ((φ, w), v) = ((0, M.response μ φ v), u) := by rw [hu]; rfl
  have hl' : HasDerivAt (fun s : ℝ ↦ ((φ, w + s • M.response μ φ v), v + s • u))
      ((0, M.response μ φ v), u) 0 := by
    have h5 : HasDerivAt (fun s : ℝ ↦ w + s • M.response μ φ v) (M.response μ φ v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (M.response μ φ v)).const_add w
    exact ((hasDerivAt_const (0 : ℝ) φ).prodMk h5).prodMk hl
  have hf := ((contDiffAt_slipCoeff_state (x := ((φ, w), v)) μ hx hv).differentiableAt
    (by norm_num)).hasFDerivAt
  have hf' : HasFDerivAt (fun x : (E × E) × H ↦ M.slipCoeff μ x.1.1 x.2)
      (fderiv ℝ (fun x : (E × E) × H ↦ M.slipCoeff μ x.1.1 x.2) ((φ, w), v))
      ((fun s : ℝ ↦ ((φ, w + s • M.response μ φ v), v + s • u)) 0) := by
    simpa using hf
  have h6 := hf'.comp_hasDerivAt (0 : ℝ) hl'
  rw [hk]
  refine h6.unique ((h4.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_)
  · rw [hc]; exact slipCoeff_eq hx μ (v + s • u)
  · have h7 : ⟪v, M.sideCoupling φ v⟫ = 0 := by
      rw [sideCoupling, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
      ring
    have h8 : ⟪fderiv ℝ M.X φ (M.response μ φ v), M.sideCoupling φ v⟫ =
        -⟪u, M.sideCoupling φ v⟫ := by
      rw [hu, inner_sub_left, real_inner_smul_left, h7]; ring
    rw [turnRate, h8, sideCoupling, ← hc, inner_sub_right, real_inner_smul_right,
      real_inner_comm u v]
    field_simp

theorem hasDerivAt_fst {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {x : ℝ → F × G} {x' : F × G} {t : ℝ} (h : HasDerivAt x x' t) :
    HasDerivAt (fun t ↦ (x t).1) x'.1 t :=
  (ContinuousLinearMap.fst ℝ F G).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_snd {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {x : ℝ → F × G} {x' : F × G} {t : ℝ} (h : HasDerivAt x x' t) :
    HasDerivAt (fun t ↦ (x t).2) x'.2 t :=
  (ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp_hasDerivAt t h

/-- A solution of the reduced equation is a slip motion. -/
theorem slipMotion_of_solution {x : ℝ → (E × E) × H} {N : ℝ → ℝ} {t₀ T : ℝ}
    (hx : ∀ t ∈ Ioo t₀ T, ((x t).1.1 ∈ M.dom ∧ (x t).2 ≠ 0) ∧ 0 ≤ N t ∧
      M.slipCoeff μ (x t).1.1 (x t).2 * N t + M.slipLoad g (x t).1.1 (x t).1.2 = 0 ∧
      HasDerivAt x (M.drift (x t) - N t • M.kick μ (x t)) t) :
    M.SlipMotion g μ (fun t ↦ (x t).1.1) (fun t ↦ (x t).1.2) (fun t ↦ (x t).2) N t₀ T := by
  refine ⟨fun t ht ↦ (hx t ht).1.1, fun t ht ↦ ?_, fun t ht ↦ (hx t ht).1.2, fun t ht ↦ ?_⟩
  · refine (hasDerivAt_fst (hasDerivAt_fst (hx t ht).2.2.2)).congr_deriv ?_
    simp [drift, kick]
  · obtain ⟨⟨hd, hv⟩, hN, he, hdx⟩ := hx t ht
    have hdyn := dynamics_slip hd g μ (x t).1.2 (x t).2 (N t)
    rw [he] at hdyn
    refine ⟨_, _, _, ?_, ?_, hdyn, rfl, hN, le_rfl, mul_zero _⟩
    · exact hasDerivAt_snd (hasDerivAt_fst hdx)
    · refine (hasDerivAt_snd hdx).congr_deriv ?_
      simp only [drift, kick, Prod.snd_sub, Prod.smul_snd, map_sub, map_smul, smul_sub, smul_smul]
      have h1 : μ * N t / (M.mass * ‖(x t).2‖) = N t * (μ / (M.mass * ‖(x t).2‖)) := by ring
      rw [h1]
      abel

/-- The state of a slip motion solves the reduced equation. -/
theorem SlipMotion.hasDerivAt_state {φ w : ℝ → E} {v : ℝ → H} {N : ℝ → ℝ} {t₀ T t : ℝ}
    (h : M.SlipMotion g μ φ w v N t₀ T) (ht : t ∈ Ioo t₀ T) :
    M.slipCoeff μ (φ t) (v t) * N t + M.slipLoad g (φ t) (w t) = 0 ∧
      HasDerivAt (fun t ↦ ((φ t, w t), v t))
        (M.drift ((φ t, w t), v t) - N t • M.kick μ ((φ t, w t), v t)) t := by
  obtain ⟨a, aₜ, F, hw, hv, hc⟩ := h.contact t ht
  obtain ⟨h1, h2, h3⟩ := hc.toDynamics.eq_of_slip (h.mem_dom t ht) hc.friction
  refine ⟨h3.symm, (((h.shape t ht).prodMk hw).prodMk hv).congr_deriv ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [drift, kick]
  · exact h1
  · rw [h2, h1]
    simp only [drift, kick, Prod.snd_sub, Prod.smul_snd, map_sub, map_smul, smul_sub, smul_smul]
    have h4 : μ * N t / (M.mass * ‖v t‖) = N t * (μ / (M.mass * ‖v t‖)) := by ring
    rw [h4]
    abel

/-- States with `slipCoeff > 0` exist arbitrarily close to a state with `slipCoeff = 0` and
`turnRate > 0`. -/
theorem frequently_slipCoeff_pos {φ w : E} {v : H} (hφ : φ ∈ M.dom) (hv : v ≠ 0)
    (hp : M.slipCoeff μ φ v = 0) (hturn : 0 < M.turnRate μ φ v) :
    ∃ᶠ x in 𝓝 ((φ, w), v), 0 < M.slipCoeff μ x.1.1 x.2 := by
  have hl : HasDerivAt (fun s : ℝ ↦ ((φ, w), v) + s • M.kick μ ((φ, w), v))
      (M.kick μ ((φ, w), v)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (M.kick μ ((φ, w), v))).const_add ((φ, w), v)
  have h0 : ((φ, w), v) + (0 : ℝ) • M.kick μ ((φ, w), v) = ((φ, w), v) := by simp
  have hf := ((contDiffAt_slipCoeff_state (x := ((φ, w), v)) μ hφ hv).differentiableAt
    (by norm_num)).hasFDerivAt
  rw [← h0] at hf
  have h1 := hf.comp_hasDerivAt (0 : ℝ) hl
  rw [h0, fderiv_slipCoeff_kick μ hφ hv] at h1
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < M.slipCoeff μ (((φ, w), v) + s • M.kick μ ((φ, w), v)).1.1
      (((φ, w), v) + s • M.kick μ ((φ, w), v)).2 := by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsGT_le_nhdsNE 0)
    filter_upwards [h3.eventually_const_lt hturn, self_mem_nhdsWithin] with s h4 h5
    have h5 : 0 < s := h5
    rw [slope_def_field] at h4
    simp only [Function.comp, h0, hp, sub_zero] at h4
    exact (div_pos_iff_of_pos_right h5).1 h4
  have h6 : Tendsto (fun s : ℝ ↦ ((φ, w), v) + s • M.kick μ ((φ, w), v)) (𝓝[>] 0)
      (𝓝 ((φ, w), v)) := by
    have := hl.continuousAt.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact h6.frequently h2.frequently

/-- **The force diverges for an open set of states.** Let `slipCoeff = 0`, `slipLoad < 0` and
`turnRate > 0` at the state `(φ, w, v)`. From every state close to it with `slipCoeff > 0` a slip
motion starts whose normal force `N` tends to infinity after a short time `T`. The state converges, in
the limit `slipCoeff = 0`, `slipLoad < 0`, and `N * √(T - t)` tends to `√(-slipLoad / (2 turnRate))`. -/
theorem exists_diverging_slipMotion [FiniteDimensional ℝ H] {φ w : E} {v : H} (hφ : φ ∈ M.dom)
    (hv : v ≠ 0) (hp : M.slipCoeff μ φ v = 0) (hb : M.slipLoad g φ w < 0)
    (hturn : 0 < M.turnRate μ φ v) {U : Set ((E × E) × H)} (hU : U ∈ 𝓝 ((φ, w), v)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V ∈ 𝓝 ((φ, w), v), ∀ x ∈ V, 0 < M.slipCoeff μ x.1.1 x.2 →
      ∃ (φ' w' : ℝ → E) (v' : ℝ → H) (N : ℝ → ℝ) (T : ℝ) (y : (E × E) × H), 0 < T ∧ T ≤ ε ∧
        M.SlipMotion g μ φ' w' v' N 0 T ∧
        (∀ t ∈ Ioo 0 T, ((φ' t, w' t), v' t) ∈ U ∧ 0 < M.slipCoeff μ (φ' t) (v' t)) ∧
        Tendsto (fun t ↦ ((φ' t, w' t), v' t)) (𝓝[>] 0) (𝓝 x) ∧
        Tendsto (fun t ↦ ((φ' t, w' t), v' t)) (𝓝[<] T) (𝓝 y) ∧
        M.slipCoeff μ y.1.1 y.2 = 0 ∧ M.slipLoad g y.1.1 y.1.2 < 0 ∧
        Tendsto N (𝓝[<] T) atTop ∧ Tendsto (fun t ↦ N t * √(T - t)) (𝓝[<] T)
          (𝓝 √(-M.slipLoad g y.1.1 y.1.2 / (2 * M.turnRate μ y.1.1 y.2))) := by
  have hU' : U ∩ {x : (E × E) × H | x.1.1 ∈ M.dom ∧ x.2 ≠ 0} ∈ 𝓝 ((φ, w), v) :=
    inter_mem hU (((continuous_fst.fst.tendsto ((φ, w), v)).eventually
      (M.isOpen_dom.mem_nhds hφ)).and
        ((continuous_snd.tendsto ((φ, w), v)).eventually_ne hv))
  obtain ⟨V, hV, key⟩ := exists_transversal_motion (x₀ := ((φ, w), v))
    (contDiffAt_slipCoeff_state μ hφ hv) (contDiffAt_slipLoad_state g hφ) (contDiffAt_drift hφ)
    (contDiffAt_kick μ hφ hv) hp hb (by rw [fderiv_slipCoeff_kick μ hφ hv]; exact hturn) hU' hε
  refine ⟨V, hV, fun x hx hpx ↦ ?_⟩
  obtain ⟨T, X, N, y, hT, hTε, hX, h0, h1, hy, h2, h3, h4, h5⟩ := key x hx hpx
  rw [fderiv_slipCoeff_kick μ hy.2.1 hy.2.2] at h5
  exact ⟨fun t ↦ (X t).1.1, fun t ↦ (X t).1.2, fun t ↦ (X t).2, N, T, y, hT, hTε,
    slipMotion_of_solution fun t ht ↦
      ⟨(hX t ht).1.2, (hX t ht).2.2.1.le, (hX t ht).2.2.2.1, (hX t ht).2.2.2.2⟩,
    fun t ht ↦ ⟨(hX t ht).1.1, (hX t ht).2.1⟩, h0, h1, h2, h3, h4, h5⟩

/-- **Repelling states.** Let `slipCoeff = 0`, `slipLoad < 0` and `turnRate < 0` at the state
`(φ, w, v)`. No slip motion with `slipCoeff > 0` tends to this state in finite time. -/
theorem SlipMotion.not_tendsto {φ w : E} {v : H} (hφ : φ ∈ M.dom) (hv : v ≠ 0)
    (hp : M.slipCoeff μ φ v = 0) (hb : M.slipLoad g φ w < 0) (hturn : M.turnRate μ φ v < 0)
    {φ' w' : ℝ → E} {v' : ℝ → H} {N : ℝ → ℝ} {t₀ T : ℝ} (hT : t₀ < T)
    (h : M.SlipMotion g μ φ' w' v' N t₀ T) (hpos : ∀ t ∈ Ioo t₀ T, 0 < M.slipCoeff μ (φ' t) (v' t)) :
    ¬ Tendsto (fun t ↦ ((φ' t, w' t), v' t)) (𝓝[<] T) (𝓝 ((φ, w), v)) :=
  not_tendsto_of_neg (P := fun x : (E × E) × H ↦ M.slipCoeff μ x.1.1 x.2)
    (b := fun x ↦ M.slipLoad g x.1.1 x.1.2) (x₀ := ((φ, w), v)) (contDiffAt_slipCoeff_state μ hφ hv)
    (contDiffAt_slipLoad_state g hφ).continuousAt (contDiffAt_drift hφ).continuousAt
    (contDiffAt_kick μ hφ hv).continuousAt hp hb
    (by rw [fderiv_slipCoeff_kick μ hφ hv]; exact hturn) hT
    fun t ht ↦ ⟨hpos t ht, h.hasDerivAt_state ht⟩

end SpatialMechanism

end LeanPainleve
