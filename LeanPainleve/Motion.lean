import LeanPainleve.Critical

/-!
# Sliding motions

A sliding motion is a solution in time of the equations of `LeanPainleve/Defs.lean` during which the
contact point stays on the floor and slides in the negative direction. The angle, the angular
velocity, the velocity of the contact point and the normal force are functions of time.
-/

namespace LeanPainleve

open Real Set Filter Topology

/-- Motion in sliding contact during the open time interval `(t₀, T)`: at every instant the
accelerations are the derivatives of the velocities, and they satisfy the dynamics and the contact
conditions with normal acceleration `0`. Parameters as in `SlidingDynamics`; `v` is the velocity of
the contact point along the floor. -/
structure SlidingMotion (m r l g μ : ℝ) (θ ω v N : ℝ → ℝ) (t₀ T : ℝ) : Prop where
  /-- The angle is acute. -/
  acute : ∀ t ∈ Ioo t₀ T, 0 < θ t ∧ θ t < π / 2
  /-- `ω` is the angular velocity. -/
  angle : ∀ t ∈ Ioo t₀ T, HasDerivAt θ (ω t) t
  /-- The contact point slides in the negative direction. -/
  sliding : ∀ t ∈ Ioo t₀ T, v t < 0
  /-- The dynamics with maintained contact. -/
  contact : ∀ t ∈ Ioo t₀ T, ∃ a α F, HasDerivAt v a t ∧ HasDerivAt ω α t ∧
    SlidingContact m r l g μ (θ t) (ω t) a 0 α (N t) F

/-- Some sliding motion reaches an angle at which the Painlevé threshold equals `μ`: the angle tends
to such a value at the end `T` of the time interval. -/
def ReachesThreshold (m r l g μ : ℝ) : Prop :=
  ∃ θ ω v N t₀ T θs, t₀ < T ∧ SlidingMotion m r l g μ θ ω v N t₀ T ∧
    0 < θs ∧ θs < π / 2 ∧ μP r l θs = μ ∧ Tendsto θ (𝓝[<] T) (𝓝 θs)

/-- The normal force of some sliding motion tends to infinity in finite time. -/
def ForceDiverges (m r l g μ : ℝ) : Prop :=
  ∃ θ ω v N t₀ T, t₀ < T ∧ SlidingMotion m r l g μ θ ω v N t₀ T ∧ Tendsto N (𝓝[<] T) atTop

/-- Angular acceleration per unit of `N / m`. -/
noncomputable def spin (r l μ θ : ℝ) : ℝ := l / r ^ 2 * (μ * sin θ - cos θ)

variable {m r l g μ : ℝ} {θ ω v N : ℝ → ℝ} {t₀ T t : ℝ}

theorem hasDerivAt_contactCoeff (r l μ θ : ℝ) :
    HasDerivAt (contactCoeff r l μ)
      (l ^ 2 / r ^ 2 * (-sin θ * (cos θ - μ * sin θ) + cos θ * (-sin θ - μ * cos θ))) θ := by
  have h := (((hasDerivAt_cos θ).mul ((hasDerivAt_cos θ).sub
    ((hasDerivAt_sin θ).const_mul μ))).const_mul (l ^ 2 / r ^ 2)).const_add 1
  exact h

theorem SlidingMotion.mono {s : ℝ} (h : SlidingMotion m r l g μ θ ω v N t₀ T) {T' : ℝ} (hs : t₀ ≤ s)
    (hT : T' ≤ T) : SlidingMotion m r l g μ θ ω v N s T' :=
  have hsub : Ioo s T' ⊆ Ioo t₀ T := Ioo_subset_Ioo hs hT
  ⟨fun t ht ↦ h.acute t (hsub ht), fun t ht ↦ h.angle t (hsub ht),
    fun t ht ↦ h.sliding t (hsub ht), fun t ht ↦ h.contact t (hsub ht)⟩

theorem SlidingMotion.normal_nonneg (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m)
    (ht : t ∈ Ioo t₀ T) : 0 ≤ N t / m := by
  obtain ⟨a, α, F, -, -, hc⟩ := h.contact t ht
  exact div_nonneg hc.normal_nonneg hm.le

/-- The normal force is determined by the state, except where `contactCoeff` vanishes. -/
theorem SlidingMotion.force_eq (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m) (hr : 0 < r)
    (ht : t ∈ Ioo t₀ T) :
    N t / m * contactCoeff r l μ (θ t) = g - l * sin (θ t) * ω t ^ 2 := by
  obtain ⟨a, α, F, -, -, hc⟩ := h.contact t ht
  have := hc.normal_accel_eq hr
  field_simp
  linarith

theorem SlidingMotion.hasDerivAt_ω (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m)
    (hr : 0 < r)
    (ht : t ∈ Ioo t₀ T) : HasDerivAt ω (spin r l μ (θ t) * (N t / m)) t := by
  obtain ⟨a, α, F, -, hω, ⟨⟨-, -, he, rfl⟩, -, -, -⟩⟩ := h.contact t ht
  convert hω using 1
  rw [spin]
  field_simp
  linear_combination -he

/-- Friction pushes the centre of mass in the positive direction: its velocity `v - l sin θ ω` has
the derivative `μ N / m`. -/
theorem SlidingMotion.hasDerivAt_centre (h : SlidingMotion m r l g μ θ ω v N t₀ T) (hm : 0 < m)
    (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun t ↦ v t - l * sin (θ t) * ω t) (μ * (N t / m)) t := by
  obtain ⟨a, α, F, hv, hω, ⟨⟨hx, -, -, rfl⟩, -, -, -⟩⟩ := h.contact t ht
  have hs := ((h.angle t ht).sin.const_mul l).mul hω
  convert hv.sub hs using 1
  field_simp
  linear_combination -hx

/-- Where `contactCoeff` vanishes, the body rotates so fast that no force is needed. -/
theorem SlidingMotion.sq_of_contactCoeff_eq_zero (h : SlidingMotion m r l g μ θ ω v N t₀ T)
    (hm : 0 < m)
    (hr : 0 < r) (ht : t ∈ Ioo t₀ T) (h0 : contactCoeff r l μ (θ t) = 0) :
    l * sin (θ t) * ω t ^ 2 = g := by
  have := h.force_eq hm hr ht
  rw [h0, mul_zero] at this
  linarith

end LeanPainleve
