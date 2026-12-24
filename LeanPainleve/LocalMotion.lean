import LeanPainleve.ContactMotion
import LeanPainleve.OneSided

/-!
# Every state can be continued for a short time

From every state of the body with its contact point on the floor, at an acute angle, there is a
velocity jump (possibly zero) that obeys the impulse laws, and after it a motion on a time interval
of positive length that obeys all the laws. This includes the paradoxical states and all borderline
cases between sliding, sticking and lift-off. In a paradoxical state the jump is necessary.
-/

namespace LeanPainleve

open Real Set Filter Topology

variable {m r l g μ τ θ₀ ω₀ u₀ : ℝ} {θ ω u : ℝ → ℝ}

/-- A function with nonnegative derivative is monotone. -/
theorem monotoneOn_Ico {x x' : ℝ → ℝ} {δ : ℝ} (h : ∀ t ∈ Ico 0 δ, HasDerivAt x (x' t) t)
    (h' : ∀ t ∈ Ico 0 δ, 0 ≤ x' t) : MonotoneOn x (Ico 0 δ) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) fun t ht ↦ ?_ <;>
    rw [interior_Ico] at ht
  · exact (h t (Ioo_subset_Ico_self ht)).differentiableAt.differentiableWithinAt
  · rw [(h t (Ioo_subset_Ico_self ht)).deriv]
    exact h' t (Ioo_subset_Ico_self ht)

theorem eventually_nonneg_of_deriv {x x' : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝[≥] 0, HasDerivAt x (x' t) t ∧ 0 ≤ x' t) (h0 : 0 ≤ x 0) :
    ∀ᶠ t in 𝓝[≥] 0, 0 ≤ x t := by
  obtain ⟨δ, hδ, H⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h
  filter_upwards [Ico_mem_nhdsGE hδ] with t ht
  exact h0.trans (monotoneOn_Ico (fun s hs ↦ (H hs).1) (fun s hs ↦ (H hs).2) ⟨le_rfl, hδ⟩ ht ht.1)

theorem eventually_nonpos_of_deriv {x x' : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝[≥] 0, HasDerivAt x (x' t) t ∧ x' t ≤ 0) (h0 : x 0 ≤ 0) :
    ∀ᶠ t in 𝓝[≥] 0, x t ≤ 0 := by
  have := eventually_nonneg_of_deriv (x := fun t ↦ -x t) (x' := fun t ↦ -x' t)
    (h.mono fun t ht ↦ ⟨ht.1.neg, by linarith [ht.2]⟩) (by linarith)
  exact this.mono fun t ht ↦ by linarith

theorem continuousAt_along {G : ℝ → ℝ → ℝ} (hG : Continuous fun p : ℝ × ℝ ↦ G p.1 p.2)
    (hθ : ContinuousAt θ 0) (hω : ContinuousAt ω 0) : ContinuousAt (fun t ↦ G (θ t) (ω t)) 0 :=
  ContinuousAt.comp (f := fun t ↦ (θ t, ω t)) (g := fun p : ℝ × ℝ ↦ G p.1 p.2)
    hG.continuousAt (hθ.prodMk hω)

theorem continuous_press : Continuous fun p : ℝ × ℝ ↦ press l g p.1 p.2 := by
  unfold press; fun_prop

theorem continuous_slipAcc : Continuous fun p : ℝ × ℝ ↦ slipAcc r l g τ p.1 p.2 := by
  unfold slipAcc press contactCoeff; fun_prop

theorem SlipSolution.continuousAt (H : SlipSolution r l g τ θ ω u) :
    ContinuousAt θ 0 ∧ ContinuousAt ω 0 ∧ ContinuousAt u 0 :=
  ⟨H.self_of_nhds.1.continuousAt, H.self_of_nhds.2.1.continuousAt,
    H.self_of_nhds.2.2.1.continuousAt⟩

theorem StickSolution.continuousAt (H : StickSolution r l g θ ω) :
    ContinuousAt θ 0 ∧ ContinuousAt ω 0 :=
  ⟨H.self_of_nhds.1.continuousAt, H.self_of_nhds.2.continuousAt⟩

/-- Normal velocity of the contact point in free flight. -/
theorem hasDerivAt_freeVelocity (θ₀ ω₀ v₀ t : ℝ) :
    HasDerivAt (fun t ↦ v₀ - g * t - l * ω₀ * (cos (θ₀ + ω₀ * t) - cos θ₀))
      (-press l g (θ₀ + ω₀ * t) ω₀) t := by
  have hθ : HasDerivAt (fun t ↦ θ₀ + ω₀ * t) ω₀ t := by
    simpa using ((hasDerivAt_id' t).const_mul ω₀).const_add θ₀
  exact ((((hasDerivAt_id' t).const_mul g).const_sub v₀).sub
    ((hθ.cos.sub_const _).const_mul _)).congr_deriv (by rw [press]; ring)

/-- Free flight is a motion while the contact point does not move down. -/
theorem exists_motion_of_free (θ₀ ω₀ u₀ v₀ : ℝ)
    (h : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ v₀ - g * t - l * ω₀ * (cos (θ₀ + ω₀ * t) - cos θ₀)) :
    ∃ θ ω u v y N F, ∃ T > 0, θ 0 = θ₀ ∧ ω 0 = ω₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ y 0 = 0 ∧
      ContactMotion m r l g μ θ ω u v y N F T := by
  obtain ⟨T, hT, hv₀⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h
  have hθ (t) : HasDerivAt (fun t ↦ θ₀ + ω₀ * t) ω₀ t := by
    simpa using ((hasDerivAt_id' t).const_mul ω₀).const_add θ₀
  have hu (t) : HasDerivAt (fun t ↦ u₀ + l * ω₀ * (sin (θ₀ + ω₀ * t) - sin θ₀))
      (l * cos (θ₀ + ω₀ * t) * ω₀ ^ 2) t :=
    ((((hθ t).sin.sub_const _).const_mul _).const_add _).congr_deriv (by ring)
  have hv (t) := hasDerivAt_freeVelocity (l := l) (g := g) θ₀ ω₀ v₀ t
  have hy (t) : HasDerivAt (fun t ↦ v₀ * t - g * t ^ 2 / 2 - l * (sin (θ₀ + ω₀ * t) - sin θ₀) +
      l * ω₀ * cos θ₀ * t) (v₀ - g * t - l * ω₀ * (cos (θ₀ + ω₀ * t) - cos θ₀)) t :=
    (((((hasDerivAt_id' t).const_mul v₀).sub
      ((((hasDerivAt_id' t).pow 2).const_mul g).div_const 2)).sub
      (((hθ t).sin.sub_const _).const_mul _)).add
        ((hasDerivAt_id' t).const_mul _)).congr_deriv (by push_cast; ring)
  have hy₀ (t) (ht : t ∈ Ico 0 T) : 0 ≤ v₀ * t - g * t ^ 2 / 2 -
      l * (sin (θ₀ + ω₀ * t) - sin θ₀) + l * ω₀ * cos θ₀ * t := by
    have := monotoneOn_Ico (δ := T) (fun s _ ↦ hy s) (fun s hs ↦ hv₀ hs) ⟨le_rfl, hT⟩ ht ht.1
    simpa using this
  refine ⟨_, fun _ ↦ ω₀, _, _, _, fun _ ↦ 0, fun _ ↦ 0, T, hT, ?_, rfl, ?_, ?_, ?_,
    fun t _ ↦ (hθ t).hasDerivWithinAt, fun t _ ↦ (hy t).hasDerivWithinAt,
    fun t _ ↦ ⟨_, _, 0, (hu t).hasDerivWithinAt, (hv t).hasDerivWithinAt,
      hasDerivWithinAt_const _ _ _, ?_, ?_, ?_⟩, hy₀, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  · simp
  · simp
  · simp
  · simp
  · ring
  · rw [press]
    ring
  · ring

/-- Lift-off: without contact force the contact point rises. -/
theorem exists_motion_of_liftOff (θ₀ ω₀ u₀ : ℝ)
    (h : ∀ᶠ t in 𝓝[≥] 0, press l g (θ₀ + ω₀ * t) ω₀ ≤ 0) :
    ∃ θ ω u v y N F, ∃ T > 0, θ 0 = θ₀ ∧ ω 0 = ω₀ ∧ u 0 = u₀ ∧ v 0 = 0 ∧ y 0 = 0 ∧
      ContactMotion m r l g μ θ ω u v y N F T := by
  refine exists_motion_of_free θ₀ ω₀ u₀ 0 (eventually_nonneg_of_deriv (h.mono fun t ht ↦
    ⟨hasDerivAt_freeVelocity θ₀ ω₀ 0 t, neg_nonneg.2 ht⟩) ?_)
  simp

/-- A contact point that moves up leaves the floor. -/
theorem exists_motion_of_rising (θ₀ ω₀ u₀ : ℝ) {v₀ : ℝ} (hv : 0 < v₀) :
    ∃ θ ω u v y N F, ∃ T > 0, θ 0 = θ₀ ∧ ω 0 = ω₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ y 0 = 0 ∧
      ContactMotion m r l g μ θ ω u v y N F T := by
  refine exists_motion_of_free θ₀ ω₀ u₀ v₀ ?_
  have h : ∀ᶠ t in 𝓝 0, 0 < v₀ - g * t - l * ω₀ * (cos (θ₀ + ω₀ * t) - cos θ₀) :=
    (hasDerivAt_freeVelocity (l := l) (g := g) θ₀ ω₀ v₀ 0).continuousAt.tendsto.eventually_const_lt
      (by simpa using hv)
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le

/-- The two sliding accelerations are related; `press` measures the gap between them. -/
theorem slipAcc_mul (μ θ ω : ℝ) :
    slipAcc r l g μ θ ω * contactCoeff r l (-μ) θ =
      slipAcc r l g (-μ) θ ω * contactCoeff r l μ θ +
        2 * μ * (1 + l ^ 2 / r ^ 2) * press l g θ ω := by
  rw [slipAcc, slipAcc, contactCoeff, contactCoeff]
  generalize l ^ 2 / r ^ 2 = q
  linear_combination (2 * μ * q * press l g θ ω) * sin_sq_add_cos_sq θ

/-- Near a state on the border between sticking and sliding, either the sticking mode stays
admissible, or the sliding mode does. -/
theorem stick_or_slip (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) (h₀ : 0 < θ₀) (h₁ : θ₀ < π / 2)
    (hb : 0 < contactCoeff r l τ θ₀) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hQ : slipAcc r l g τ θ₀ ω₀ = 0) :
    (∀ θ ω, θ 0 = θ₀ → ω 0 = ω₀ → StickSolution r l g θ ω →
      ∀ᶠ t in 𝓝[≥] 0, 0 ≤ σ * slipAcc r l g τ (θ t) (ω t)) ∨
    (∀ θ ω u, θ 0 = θ₀ → ω 0 = ω₀ → SlipSolution r l g τ θ ω u →
      ∀ᶠ t in 𝓝[≥] 0, σ * slipAcc r l g τ (θ t) (ω t) ≤ 0) := by
  have hJ : 0 < r ^ 2 + l ^ 2 := by positivity
  have hc₀ := cos_pos_of_acute h₀ h₁
  -- energy of the pendulum, and the sliding acceleration on the level of the initial state
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * (g * l / (r ^ 2 + l ^ 2)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ, U = fun x ↦ ω₀ ^ 2 + κ * (sin θ₀ - sin x) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = l ^ 2 / r ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun x ↦ q * sin x * (τ * sin x - cos x) + τ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun x ↦ 1 + q * (cos x * (cos x - τ * sin x)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x ↦ B x * (l * cos x * U x) +
      (g - l * sin x * U x) * X x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun x ↦ B x * (l * cos x) - l * sin x * X x := ⟨_, rfl⟩
  have hsplit (x y : ℝ) : slipAcc r l g τ x y = G x + w x * (y ^ 2 - U x) := by
    rw [slipAcc, press, contactCoeff, hG, hw, hX, hB, hq]
    ring
  have hstick (x : ℝ) : stickAngAcc r l g x = -(κ / 2 * cos x) := by
    rw [stickAngAcc, hκ]; field_simp
  have hU₀ : U θ₀ = ω₀ ^ 2 := by rw [hU]; simp
  have hG₀ : G θ₀ = 0 := by have := hsplit θ₀ ω₀; rw [hQ, hU₀] at this; linarith
  have hκ₀ : 0 < κ := by rw [hκ]; positivity
  have hα₀ : stickAngAcc r l g θ₀ < 0 := by rw [hstick]; linarith [mul_pos (half_pos hκ₀) hc₀]
  have hw_cont : Continuous w := by rw [hw, hB, hX]; fun_prop
  -- the direction in which the angle moves
  obtain ⟨ς, hς, hdir⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ (ω α : ℝ → ℝ), ω 0 = ω₀ →
      (∀ᶠ t in 𝓝 0, HasDerivAt ω (α t) t) → ContinuousAt α 0 → α 0 < 0 →
      ∀ᶠ t in 𝓝[≥] 0, 0 ≤ ς * ω t := by
    obtain hω | hω := lt_or_ge 0 ω₀
    · refine ⟨1, Or.inl rfl, fun ω α h0 hd _ _ ↦ ?_⟩
      have : ∀ᶠ t in 𝓝 0, 0 < ω t :=
        hd.self_of_nhds.continuousAt.tendsto.eventually_const_lt (by rwa [h0])
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ by linarith
    · refine ⟨-1, Or.inr rfl, fun ω α h0 hd hc hα ↦ ?_⟩
      have h1 : ∀ᶠ t in 𝓝 0, α t < 0 := hc.tendsto.eventually_lt_const hα
      have := eventually_nonpos_of_deriv (x := ω) (x' := α)
        (((hd.and h1).filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ ⟨ht.1, ht.2.le⟩) (by rwa [h0])
      exact this.mono fun t ht ↦ by linarith
  have hς₂ : ς * ς = 1 := by obtain h | h := hς <;> rw [h] <;> norm_num
  have han : AnalyticAt ℝ (fun x ↦ σ * G (θ₀ + ς * x)) 0 := by
    rw [hG, hB, hX, hU]
    fun_prop
  have hθς (x : ℝ) : θ₀ + ς * (ς * (x - θ₀)) = x := by
    rw [← mul_assoc, hς₂]; ring
  -- the rescaled angle grows from zero
  have hgrow {θ ω : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hθ0 : θ 0 = θ₀)
      (hd : ∀ᶠ t in 𝓝 0, HasDerivAt θ (ω t) t) (hs : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ ς * ω t) :
      ∃ δ > 0, (∀ t ∈ Ico 0 δ, ς * (θ t - θ₀) ∈ Icc 0 ε) ∧
        MonotoneOn (fun t ↦ ς * (θ t - θ₀)) (Ico 0 δ) := by
    have hc : ContinuousAt (fun t ↦ ς * (θ t - θ₀)) 0 :=
      ((hd.self_of_nhds.continuousAt).sub_const _).const_mul _
    have h1 : ∀ᶠ t in 𝓝 0, ς * (θ t - θ₀) < ε :=
      hc.tendsto.eventually_lt_const (by simpa [hθ0] using hε)
    obtain ⟨δ, hδ, H⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      (((hd.and h1).filter_mono nhdsWithin_le_nhds).and hs)
    have hmono : MonotoneOn (fun t ↦ ς * (θ t - θ₀)) (Ico 0 δ) :=
      monotoneOn_Ico (fun t ht ↦ ((H ht).1.1.sub_const _).const_mul ς) fun t ht ↦ (H ht).2
    refine ⟨δ, hδ, fun t ht ↦ ⟨?_, (H ht).1.2.le⟩, hmono⟩
    simpa [hθ0] using hmono ⟨le_rfl, hδ⟩ ht ht.1
  obtain ⟨ε, hε, hcase | hcase⟩ := nonneg_or_strictAntiOn han (by simp [hG₀])
  · -- sticking: the energy is constant
    left
    intro θ ω hθ0 hω0 H
    obtain ⟨hcθ, hcω⟩ := H.continuousAt
    have hα : ContinuousAt (fun t ↦ stickAngAcc r l g (θ t)) 0 := by
      simp only [hstick]
      fun_prop
    have hs := hdir ω _ hω0 (H.mono fun t ht ↦ ht.2) hα (by simpa [hθ0] using hα₀)
    obtain ⟨δ, hδ, h1, -⟩ := hgrow hε hθ0 (H.mono fun t ht ↦ ht.1) hs
    obtain ⟨δ', hδ', h2⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (H.filter_mono nhdsWithin_le_nhds)
    have hen (t) (ht : t ∈ Ico 0 δ') : ω t ^ 2 - U (θ t) = 0 := by
      have hd (s) (hs : s ∈ Ico 0 δ') : HasDerivAt (fun s ↦ ω s ^ 2 - U (θ s)) 0 s := by
        rw [hU]
        refine (((h2 hs).2.pow 2).sub
          ((((h2 hs).1.sin.const_sub _).const_mul κ).const_add _)).congr_deriv ?_
        rw [hstick]
        push_cast
        ring
      have h3 := monotoneOn_Ico hd (fun _ _ ↦ le_rfl) ⟨le_rfl, hδ'⟩ ht ht.1
      have h4 := monotoneOn_Ico (fun s hs ↦ (hd s hs).neg) (fun _ _ ↦ by simp) ⟨le_rfl, hδ'⟩ ht ht.1
      simp only [Pi.neg_apply, hθ0, hω0, hU₀, sub_self] at h3 h4
      linarith
    filter_upwards [Ico_mem_nhdsGE hδ, Ico_mem_nhdsGE hδ'] with t ht ht'
    have h3 := hcase _ (h1 t ht)
    simp only [hθς] at h3
    rwa [hsplit, hen t ht', mul_zero, add_zero]
  · -- sliding: the energy changes too slowly to reverse the sign
    right
    intro θ ω u hθ0 hω0 H
    obtain ⟨hcθ, hcω, -⟩ := H.continuousAt
    have hcb : ContinuousAt (fun t ↦ contactCoeff r l τ (θ t)) 0 :=
      (continuous_contactCoeff r l τ).continuousAt.comp hcθ
    have hb0 : contactCoeff r l τ (θ 0) ≠ 0 := by rw [hθ0]; exact hb.ne'
    have hα : ContinuousAt (fun t ↦ slipAngAcc r l g τ (θ t) (ω t)) 0 := by
      have h1 : ContinuousAt (fun t ↦ press l g (θ t) (ω t)) 0 :=
        continuousAt_along continuous_press hcθ hcω
      have h2 := h1.div hcb hb0
      unfold slipAngAcc slipForce
      fun_prop
    have hα₁ : slipAngAcc r l g τ (θ 0) (ω 0) < 0 := by
      have := slipAngAcc_sub (g := g) hr hb.ne' ω₀
      rw [hQ, mul_zero] at this
      rw [hθ0, hω0]
      linarith
    have hs := hdir ω _ hω0 (H.mono fun t ht ↦ ht.2.1) hα hα₁
    obtain ⟨δ, hδ, h1, hmono⟩ := hgrow hε hθ0 (H.mono fun t ht ↦ ht.1) hs
    obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun t ↦ 2 * ω t *
        (l * sin (θ t) / ((r ^ 2 + l ^ 2) * contactCoeff r l τ (θ t))) := ⟨_, rfl⟩
    have hcc : ContinuousAt c 0 := by
      rw [hc]
      have : ContinuousAt (fun t ↦ l * sin (θ t) /
          ((r ^ 2 + l ^ 2) * contactCoeff r l τ (θ t))) 0 :=
        ((continuous_sin.continuousAt.comp hcθ).const_mul l).div (hcb.const_mul _)
          (mul_ne_zero hJ.ne' hb0)
      fun_prop
    have hC : ∀ᶠ t in 𝓝 0, |c t| < |c 0| + 1 :=
      hcc.abs.tendsto.eventually_lt_const (lt_add_one _)
    have hW : ∀ᶠ t in 𝓝 0, |w (θ t)| < |w (θ 0)| + 1 :=
      (hw_cont.continuousAt.comp hcθ).abs.tendsto.eventually_lt_const (lt_add_one _)
    obtain ⟨δ', hδ', h2⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      (((H.and hC).and hW).filter_mono nhdsWithin_le_nhds)
    have hδ₂ : 0 < min δ δ' := lt_min hδ hδ'
    have hsub₁ : Ico 0 (min δ δ') ⊆ Ico 0 δ := Ico_subset_Ico_right (min_le_left _ _)
    have hsub₂ : Ico 0 (min δ δ') ⊆ Ico 0 δ' := Ico_subset_Ico_right (min_le_right _ _)
    have hσG (t) (ht : t ∈ Ico 0 (min δ δ')) : 0 ≤ -(σ * G (θ t)) := by
      have h3 := hcase.antitoneOn ⟨le_rfl, hε.le⟩ (h1 t (hsub₁ ht)) (h1 t (hsub₁ ht)).1
      simp only [hθς, mul_zero, add_zero, hG₀] at h3
      linarith
    have habs (x : ℝ) : |σ * x| = |x| := by
      obtain h | h := hσ <;> simp [h]
    have hanti : MonotoneOn (fun t ↦ -(σ * G (θ t))) (Ico 0 (min δ δ')) := by
      intro s hs t ht hst
      have h3 := hcase.antitoneOn (h1 s (hsub₁ hs)) (h1 t (hsub₁ ht))
        (hmono (hsub₁ hs) (hsub₁ ht) hst)
      simp only [hθς] at h3
      simp only
      linarith
    have key := abs_le_of_deriv_le (e := fun t ↦ ω t ^ 2 - U (θ t))
      (e' := fun t ↦ c t * slipAcc r l g τ (θ t) (ω t)) (h := fun t ↦ -(σ * G (θ t)))
      (C := |c 0| + 1) (W := |w (θ 0)| + 1) (by positivity) (by positivity) hδ₂
      (fun t ht ↦ by
        obtain ⟨⟨⟨h3, h4, -, h5⟩, -⟩, -⟩ := h2 (hsub₂ ht)
        rw [hU]
        refine ((h4.pow 2).sub (((h3.sin.const_sub _).const_mul κ).const_add _)).congr_deriv ?_
        have h6 := slipAngAcc_sub (g := g) hr h5.ne' (ω t)
        rw [hstick] at h6
        rw [hc]
        push_cast
        linear_combination 2 * ω t * h6)
      (by simp only [hθ0, hω0, hU₀, sub_self])
      (fun t ht ↦ by
        obtain ⟨⟨-, h3⟩, h4⟩ := h2 (hsub₂ ht)
        rw [abs_mul, hsplit]
        have h5 : |G (θ t)| = -(σ * G (θ t)) := by
          rw [← habs, abs_of_nonpos (by linarith [hσG t ht])]
        have h6 : |G (θ t) + w (θ t) * (ω t ^ 2 - U (θ t))| ≤
            -(σ * G (θ t)) + (|w (θ 0)| + 1) * |ω t ^ 2 - U (θ t)| := by
          rw [← h5]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          gcongr
        gcongr) hanti hσG
    filter_upwards [key, Ico_mem_nhdsGE hδ₂] with t ht1 ht2
    have h3 := (h2 (hsub₂ ht2)).2
    rw [hsplit, mul_add]
    have h4 : σ * (w (θ t) * (ω t ^ 2 - U (θ t))) ≤ (|w (θ 0)| + 1) * |ω t ^ 2 - U (θ t)| := by
      refine (le_abs_self _).trans ?_
      rw [habs, abs_mul]
      gcongr
    linarith

theorem SlipSolution.eventually_nonneg (H : SlipSolution r l g τ θ ω u) (hu : u 0 = 0)
    (h : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ slipAcc r l g τ (θ t) (ω t)) : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ u t :=
  eventually_nonneg_of_deriv (((H.filter_mono nhdsWithin_le_nhds).and h).mono fun _ ht ↦
    ⟨ht.1.2.2.1, div_nonneg ht.2 ht.1.2.2.2.le⟩) hu.ge

theorem SlipSolution.eventually_nonpos (H : SlipSolution r l g τ θ ω u) (hu : u 0 = 0)
    (h : ∀ᶠ t in 𝓝[≥] 0, slipAcc r l g τ (θ t) (ω t) ≤ 0) : ∀ᶠ t in 𝓝[≥] 0, u t ≤ 0 :=
  eventually_nonpos_of_deriv (((H.filter_mono nhdsWithin_le_nhds).and h).mono fun _ ht ↦
    ⟨ht.1.2.2.1, div_nonpos_of_nonpos_of_nonneg ht.2 ht.1.2.2.2.le⟩) hu.le

/-- The floor pushes for a short time, if it does so at first, or if it is about to. -/
theorem SlipSolution.eventually_press (H : SlipSolution r l g τ θ ω u) (hl : 0 < l)
    (hc : 0 < cos (θ 0))
    (h : 0 < press l g (θ 0) (ω 0) ∨ press l g (θ 0) (ω 0) = 0 ∧ ω 0 < 0) :
    ∀ᶠ t in 𝓝[≥] 0, 0 ≤ press l g (θ t) (ω t) := by
  obtain ⟨hcθ, hcω, -⟩ := H.continuousAt
  obtain h | ⟨h, hω⟩ := h
  · have h1 : ∀ᶠ t in 𝓝 0, 0 < press l g (θ t) (ω t) :=
      (continuousAt_along continuous_press hcθ hcω).tendsto.eventually_const_lt h
    exact (h1.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
  · have h1 : ∀ᶠ t in 𝓝 0, ω t < 0 := hcω.tendsto.eventually_lt_const hω
    have h2 : ∀ᶠ t in 𝓝 0, 0 < cos (θ t) :=
      (continuous_cos.continuousAt.comp hcθ).tendsto.eventually_const_lt hc
    obtain ⟨ε, hε, K⟩ := Metric.eventually_nhds_iff_ball.1 ((H.and h1).and h2)
    have K' (t) (ht : t ∈ Ioo (-ε) ε) := K t (by simpa [Real.ball_eq_Ioo] using ht)
    have hp : ContinuousOn (fun t ↦ -(2 * l * sin (θ t) * ω t) * (l / r ^ 2 *
        (τ * sin (θ t) - cos (θ t))) / contactCoeff r l τ (θ t)) (Ioo (-ε) ε) := by
      intro t ht
      obtain ⟨⟨⟨h3, h4, -, h5⟩, -⟩, -⟩ := K' t ht
      have h6 := h3.continuousAt
      have h7 := h4.continuousAt
      have h8 : ContinuousAt (fun t ↦ contactCoeff r l τ (θ t)) t :=
        (continuous_contactCoeff r l τ).continuousAt.comp h6
      exact (ContinuousAt.div (by fun_prop) h8 h5.ne').continuousWithinAt
    have key := nonneg_of_linear_ineq hp (x₀ := 0) ⟨by linarith, hε⟩
      (w := fun t ↦ press l g (θ t) (ω t))
      (w' := fun t ↦ -(l * cos (θ t) * ω t ^ 3) -
        2 * l * sin (θ t) * ω t * slipAngAcc r l g τ (θ t) (ω t))
      (fun t ht ↦ by
        obtain ⟨⟨⟨h3, h4, -, -⟩, -⟩, -⟩ := K' t ht
        unfold press
        refine (((h3.sin.const_mul l).mul (h4.pow 2)).const_sub g).congr_deriv ?_
        simp only [Pi.pow_apply]
        push_cast
        ring)
      (fun t ht ↦ by
        obtain ⟨⟨⟨-, -, -, h5⟩, h6⟩, h7⟩ := K' t ht
        have h8 : 0 ≤ l * cos (θ t) * (-ω t) ^ 3 := by
          have := neg_pos.2 h6
          positivity
        have h9 : -(2 * l * sin (θ t) * ω t) * (l / r ^ 2 * (τ * sin (θ t) - cos (θ t))) /
            contactCoeff r l τ (θ t) * press l g (θ t) (ω t) =
            -(2 * l * sin (θ t) * ω t * slipAngAcc r l g τ (θ t) (ω t)) := by
          rw [slipAngAcc, slipForce]
          ring
        simp only [h9]
        linarith [show (-ω t) ^ 3 = -(ω t ^ 3) by ring,
          show l * cos (θ t) * (-ω t) ^ 3 = -(l * cos (θ t) * ω t ^ 3) by ring])
      (by simp only [h, le_refl])
    filter_upwards [Ico_mem_nhdsGE hε] with t ht using key t ht

theorem contactCoeff_neg_pos (hμ : 0 ≤ μ) (h₀ : 0 < θ₀) (h₁ : θ₀ < π / 2) :
    0 < contactCoeff r l (-μ) θ₀ := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have : 0 ≤ l ^ 2 / r ^ 2 * (cos θ₀ * (cos θ₀ - -μ * sin θ₀)) := by
    have h2 : 0 ≤ cos θ₀ - -μ * sin θ₀ := by linarith [mul_nonneg hμ hs.le]
    positivity
  rw [contactCoeff]
  linarith

/-- The sticking mode is a motion if neither sliding mode would start. -/
theorem exists_motion_of_stick (hm : 0 < m) (hr : 0 < r) (hμ : 0 < μ) (H : StickSolution r l g θ ω)
    (h1 : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ slipAcc r l g μ (θ t) (ω t))
    (h2 : ∀ᶠ t in 𝓝[≥] 0, slipAcc r l g (-μ) (θ t) (ω t) ≤ 0) :
    ∃ v y N F, ∃ T > 0, v 0 = 0 ∧ y 0 = 0 ∧
      ContactMotion m r l g μ θ ω (fun _ ↦ 0) v y N F T := by
  have hq : 0 < 1 + l ^ 2 / r ^ 2 := by positivity
  have key : ∀ᶠ t in 𝓝[≥] 0, |stickFriction r l g (θ t) (ω t)| ≤
      μ * stickNormal r l g (θ t) (ω t) := by
    filter_upwards [h1, h2] with t h3 h4
    rw [slipAcc_eq hr] at h3 h4
    have h5 := nonneg_of_mul_nonneg_right h3 hq
    have h6 := nonpos_of_mul_nonpos_right h4 hq
    rw [abs_le]
    constructor <;> linarith
  refine H.exists_motion hm hr (key.mono fun t ht ↦ ?_) key
  exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans ht) hμ

/-- **Local existence**: from every state with the contact point on the floor and no normal
velocity a motion exists for a short time, unless the state is paradoxical: the point slides to the
left, the contact coefficient is not positive, and the body does not lift off by itself. -/
theorem exists_motion_of_state (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) (hμ : 0 ≤ μ)
    (h₀ : 0 < θ₀) (h₁ : θ₀ < π / 2) (ω₀ u₀ : ℝ)
    (hu : u₀ < 0 → contactCoeff r l μ θ₀ ≤ 0 →
      press l g θ₀ ω₀ < 0 ∨ press l g θ₀ ω₀ = 0 ∧ 0 < ω₀) :
    ∃ θ ω u v y N F, ∃ T > 0, θ 0 = θ₀ ∧ ω 0 = ω₀ ∧ u 0 = u₀ ∧ v 0 = 0 ∧ y 0 = 0 ∧
      ContactMotion m r l g μ θ ω u v y N F T := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hθc : Continuous fun t ↦ press l g (θ₀ + ω₀ * t) ω₀ := by unfold press; fun_prop
  -- lift-off
  obtain hD | hD := lt_or_ge (press l g θ₀ ω₀) 0
  · refine exists_motion_of_liftOff θ₀ ω₀ u₀ ?_
    have h1 : ∀ᶠ t in 𝓝 0, press l g (θ₀ + ω₀ * t) ω₀ < 0 :=
      hθc.continuousAt.tendsto.eventually_lt_const (by simpa using hD)
    exact (h1.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
  have hω₀ : press l g θ₀ ω₀ = 0 → ω₀ ≠ 0 := by
    rintro h rfl
    rw [press, zero_pow two_ne_zero, mul_zero, sub_zero] at h
    exact hg.ne' h
  by_cases hup : press l g θ₀ ω₀ = 0 ∧ 0 < ω₀
  · refine exists_motion_of_liftOff θ₀ ω₀ u₀ ?_
    have h1 : ∀ᶠ t in 𝓝 0, θ₀ + ω₀ * t < π / 2 := by
      have : ContinuousAt (fun t ↦ θ₀ + ω₀ * t) 0 := by fun_prop
      exact this.tendsto.eventually_lt_const (by simpa using h₁)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    have h2 : 0 ≤ ω₀ * t := mul_nonneg hup.2.le ht'
    have h3 : sin θ₀ ≤ sin (θ₀ + ω₀ * t) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht.le (by linarith)
    have h4 := hup.1
    rw [press] at h4 ⊢
    have h5 : l * sin θ₀ * ω₀ ^ 2 ≤ l * sin (θ₀ + ω₀ * t) * ω₀ ^ 2 := by gcongr
    linarith
  have hpush : 0 < press l g θ₀ ω₀ ∨ press l g θ₀ ω₀ = 0 ∧ ω₀ < 0 := by
    obtain h | h := hD.lt_or_eq
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, (hω₀ h.symm).lt_of_le ?_⟩
      by_contra! h'
      exact hup ⟨h.symm, h'⟩
  -- the sliding mode, once the direction is known
  have slide (τ : ℝ) (hτ : |τ| ≤ μ) (hb : 0 < contactCoeff r l τ θ₀)
      (hdir : ∀ θ ω u, θ 0 = θ₀ → ω 0 = ω₀ → u 0 = u₀ → SlipSolution r l g τ θ ω u →
        ∀ᶠ t in 𝓝[≥] 0, (u t < 0 → τ = μ) ∧ (0 < u t → τ = -μ)) :
      ∃ θ ω u v y N F, ∃ T > 0, θ 0 = θ₀ ∧ ω 0 = ω₀ ∧ u 0 = u₀ ∧ v 0 = 0 ∧ y 0 = 0 ∧
        ContactMotion m r l g μ θ ω u v y N F T := by
    obtain ⟨θ, ω, u, h1, h2, h3, H⟩ := exists_slipSolution (g := g) hb ω₀ u₀
    obtain ⟨v, y, N, F, T, hT, h4, h5, h6⟩ := H.exists_motion hm hr hτ
      (H.eventually_press hl (by rwa [h1]) (by rwa [h1, h2])) (hdir θ ω u h1 h2 h3 H)
    exact ⟨θ, ω, u, v, y, N, F, T, hT, h1, h2, h3, h4, h5, h6⟩
  have hb' : 0 < contactCoeff r l (-μ) θ₀ := contactCoeff_neg_pos hμ h₀ h₁
  have hμa : |μ| ≤ μ := (abs_of_nonneg hμ).le
  have hμb : |-μ| ≤ μ := by rwa [abs_neg]
  obtain hu₀ | hu₀ | hu₀ := lt_trichotomy u₀ 0
  · have hb : 0 < contactCoeff r l μ θ₀ := by
      by_contra! hb
      exact (hu hu₀ hb).elim hD.not_gt hup
    refine slide μ hμa hb fun θ ω u _ _ h3 H ↦ ?_
    have : ∀ᶠ t in 𝓝 0, u t < 0 := H.continuousAt.2.2.tendsto.eventually_lt_const (by rwa [h3])
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦
      ⟨fun _ ↦ rfl, fun h ↦ absurd h ht.not_gt⟩
  swap
  · refine slide (-μ) hμb hb' fun θ ω u _ _ h3 H ↦ ?_
    have : ∀ᶠ t in 𝓝 0, 0 < u t := H.continuousAt.2.2.tendsto.eventually_const_lt (by rwa [h3])
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦
      ⟨fun h ↦ absurd h ht.not_gt, fun _ ↦ rfl⟩
  subst hu₀
  -- the contact point is at rest
  have right (h : ∀ θ ω u, θ 0 = θ₀ → ω 0 = ω₀ → SlipSolution r l g (-μ) θ ω u →
      ∀ᶠ t in 𝓝[≥] 0, 0 ≤ slipAcc r l g (-μ) (θ t) (ω t)) :=
    slide (-μ) hμb hb' fun θ ω u h1 h2 h3 H ↦ (H.eventually_nonneg h3 (h θ ω u h1 h2 H)).mono
      fun _ ht ↦ ⟨fun h ↦ absurd ht h.not_ge, fun _ ↦ rfl⟩
  have left (hb : 0 < contactCoeff r l μ θ₀) (h : ∀ θ ω u, θ 0 = θ₀ → ω 0 = ω₀ →
      SlipSolution r l g μ θ ω u → ∀ᶠ t in 𝓝[≥] 0, slipAcc r l g μ (θ t) (ω t) ≤ 0) :=
    slide μ hμa hb fun θ ω u h1 h2 h3 H ↦ (H.eventually_nonpos h3 (h θ ω u h1 h2 H)).mono
      fun _ ht ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd ht h.not_ge⟩
  obtain hμ₀ | hμ₀ := hμ.eq_or_lt
  · subst hμ₀
    refine slide 0 (by simp) (by simpa using hb') fun θ ω u _ _ _ _ ↦ Eventually.of_forall
      fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ by simp⟩
  obtain hR | hR := lt_or_ge 0 (slipAcc r l g (-μ) θ₀ ω₀)
  · refine right fun θ ω u h1 h2 H ↦ ?_
    have : ∀ᶠ t in 𝓝 0, 0 < slipAcc r l g (-μ) (θ t) (ω t) :=
      (continuousAt_along continuous_slipAcc H.continuousAt.1 H.continuousAt.2.1).tendsto
        |>.eventually_const_lt
        (by rwa [h1, h2])
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
  -- gravity presses the point down, since otherwise it would slide to the right
  have hD₀ : 0 < press l g θ₀ ω₀ := by
    refine hD.lt_of_ne fun h ↦ hR.not_gt ?_
    have h1 : 0 < ω₀ ^ 2 := by have := hω₀ h.symm; positivity
    rw [slipAcc, ← h, zero_mul, add_zero]
    positivity
  have hgap : 0 < 2 * μ * (1 + l ^ 2 / r ^ 2) * press l g θ₀ ω₀ := by positivity
  have hmul := slipAcc_mul (r := r) (l := l) (g := g) μ θ₀ ω₀
  have hb_of (hP : slipAcc r l g μ θ₀ ω₀ ≤ 0) : 0 < contactCoeff r l μ θ₀ := by
    by_contra! hb
    linarith [mul_nonneg_of_nonpos_of_nonpos hR hb, mul_nonpos_of_nonpos_of_nonneg hP hb'.le]
  obtain ⟨θs, ωs, hθs, hωs, Hs⟩ := exists_stickSolution (l := l) (g := g) hr θ₀ ω₀
  have stick (h3 : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ slipAcc r l g μ (θs t) (ωs t))
      (h4 : ∀ᶠ t in 𝓝[≥] 0, slipAcc r l g (-μ) (θs t) (ωs t) ≤ 0) :
      ∃ θ ω u v y N F, ∃ T > 0, θ 0 = θ₀ ∧ ω 0 = ω₀ ∧ u 0 = 0 ∧ v 0 = 0 ∧ y 0 = 0 ∧
        ContactMotion m r l g μ θ ω u v y N F T := by
    obtain ⟨v, y, N, F, T, hT, h5, h6, h7⟩ := exists_motion_of_stick hm hr hμ₀ Hs h3 h4
    exact ⟨θs, ωs, fun _ ↦ 0, v, y, N, F, T, hT, hθs, hωs, rfl, h5, h6, h7⟩
  have hcs (τ : ℝ) := continuousAt_along (continuous_slipAcc (r := r) (l := l) (g := g) (τ := τ))
    Hs.continuousAt.1 Hs.continuousAt.2
  have hRs (h : slipAcc r l g (-μ) θ₀ ω₀ < 0) :
      ∀ᶠ t in 𝓝[≥] 0, slipAcc r l g (-μ) (θs t) (ωs t) ≤ 0 := by
    have : ∀ᶠ t in 𝓝 0, slipAcc r l g (-μ) (θs t) (ωs t) < 0 :=
      (hcs (-μ)).tendsto.eventually_lt_const (by rwa [hθs, hωs])
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
  obtain hP | hP | hP := lt_trichotomy (slipAcc r l g μ θ₀ ω₀) 0
  · refine left (hb_of hP.le) fun θ ω u h1 h2 H ↦ ?_
    have : ∀ᶠ t in 𝓝 0, slipAcc r l g μ (θ t) (ω t) < 0 :=
      (continuousAt_along continuous_slipAcc H.continuousAt.1 H.continuousAt.2.1).tendsto
        |>.eventually_lt_const
        (by rwa [h1, h2])
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
  · have hR' : slipAcc r l g (-μ) θ₀ ω₀ < 0 := by
      refine hR.lt_of_ne fun h ↦ ?_
      rw [hP, h] at hmul
      linarith
    obtain h | h := stick_or_slip hr hl hg h₀ h₁ (hb_of hP.le) (Or.inl rfl) hP
    · exact stick (by simpa using h θs ωs hθs hωs Hs) (hRs hR')
    · exact left (hb_of hP.le) fun θ ω u h1 h2 H ↦ by simpa using h θ ω u h1 h2 H
  · have hPs : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ slipAcc r l g μ (θs t) (ωs t) := by
      have : ∀ᶠ t in 𝓝 0, 0 < slipAcc r l g μ (θs t) (ωs t) :=
        (hcs μ).tendsto.eventually_const_lt (by rwa [hθs, hωs])
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
    obtain hR' | hR' := hR.lt_or_eq
    · exact stick hPs (hRs hR')
    · obtain h | h := stick_or_slip hr hl hg h₀ h₁ hb' (Or.inr rfl) hR'
      · exact stick hPs ((h θs ωs hθs hωs Hs).mono fun _ ht ↦ by linarith)
      · exact right fun θ ω u h1 h2 H ↦ (h θ ω u h1 h2 H).mono fun _ ht ↦ by linarith

/-- **In a paradoxical state there is no motion**, not even for a short time: `ContactMotion` allows
no velocity jump. -/
theorem no_motion_of_paradox {v y N F : ℝ → ℝ} {T : ℝ} (hm : 0 < m) (hr : 0 < r) (hT : 0 < T)
    (hD : 0 < press l g (θ 0) (ω 0)) (hb : contactCoeff r l μ (θ 0) ≤ 0) (hu : u 0 < 0)
    (hv : v 0 = 0) (hy : y 0 = 0) : ¬ ContactMotion m r l g μ θ ω u v y N F T := by
  intro H
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  obtain ⟨a, aₙ, α, -, h2, h3, -, h5, h6⟩ := H.dynamics 0 h0
  have hθ := (H.angle 0 h0).continuousWithinAt
  have hω := h3.continuousWithinAt
  -- without contact force the point would accelerate downwards for a short time
  have hp : ∀ᶠ t in 𝓝[≥] 0, 0 < press l g (θ t) (ω t) := by
    have : ContinuousWithinAt (fun t ↦ press l g (θ t) (ω t)) (Ici 0) 0 := by
      unfold press
      exact continuousWithinAt_const.sub
        ((continuousWithinAt_const.mul (continuous_sin.continuousAt.comp_continuousWithinAt hθ)).mul
          (hω.pow 2))
    exact this.tendsto.eventually_const_lt hD
  obtain ha | ha := lt_or_ge 0 aₙ
  · have hv' : ∀ᶠ t in 𝓝[>] 0, 0 < v t := by
      have h7 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
        (h2.mono (Ioi_subset_Ici le_rfl)) |>.eventually_const_lt ha
      filter_upwards [h7, self_mem_nhdsWithin] with t h8 h9
      rw [slope_def_field, hv, sub_zero, sub_zero] at h8
      exact (div_pos_iff_of_pos_right h9).1 h8
    obtain ⟨δ, hδ, K⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (hv'.and (hp.filter_mono (nhdsWithin_mono _ (Ioi_subset_Ici le_rfl))))
    have hδT : 0 < min δ T := lt_min hδ hT
    have hsub {t : ℝ} (ht : t ∈ Ioo 0 (min δ T)) : t ∈ Ioo 0 δ ∧ t ∈ Ico 0 T :=
      ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, ht.1.le, ht.2.trans_le (min_le_right _ _)⟩
    have hsub' {t : ℝ} (ht : t ∈ Ico 0 (min δ T)) : t ∈ Ico 0 T :=
      ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have hy' : StrictMonoOn y (Ico 0 (min δ T)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun t ht ↦ ?_) fun t ht ↦ ?_
      · exact (H.height t (hsub' ht)).continuousWithinAt.mono fun _ h ↦ h.1
      · rw [interior_Ico] at ht
        rw [((H.height t (hsub ht).2).hasDerivAt (Ici_mem_nhds ht.1)).deriv]
        exact (K (hsub ht).1).1
    have hvd : AntitoneOn v (Ico 0 (min δ T)) := by
      have hd (t) (ht : t ∈ Ioo 0 (min δ T)) : HasDerivAt v (-press l g (θ t) (ω t)) t := by
        obtain ⟨-, b, β, -, k2, -, -, k5, k6⟩ := H.dynamics t (hsub ht).2
        have hyt : 0 < y t := by
          simpa [hy] using hy' ⟨le_rfl, hδT⟩ (Ioo_subset_Ico_self ht) ht.1
        have hN : N t = 0 := (mul_eq_zero.1 (H.complementarity t (hsub ht).2)).resolve_right hyt.ne'
        have hF : F t = 0 := by simpa [hN] using H.cone t (hsub ht).2
        have hβ : β = 0 := by
          have : m * r ^ 2 * β = 0 := by rw [k6, hN, hF]; ring
          exact (mul_eq_zero.1 this).resolve_left (by positivity)
        have hb : b = -press l g (θ t) (ω t) := by
          rw [hN, hβ] at k5
          rw [press]
          refine mul_left_cancel₀ hm.ne' ?_
          linear_combination k5
        exact hb ▸ k2.hasDerivAt (Ici_mem_nhds ht.1)
      refine antitoneOn_of_deriv_nonpos (convex_Ico _ _) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        fun t ht ↦ ?_
      · obtain ⟨-, b, -, -, k2, -⟩ := H.dynamics t (hsub' ht)
        exact k2.continuousWithinAt.mono fun _ h ↦ h.1
      · rw [interior_Ico] at ht
        exact (hd t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ico] at ht
        rw [(hd t ht).deriv]
        linarith [(K (hsub ht).1).2]
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hδT
    have h8 := hvd ⟨le_rfl, hδT⟩ (Ioo_subset_Ico_self ht) ht.1.le
    linarith [(K (hsub ht).1).1]
  · -- the point stays on the floor or would enter it, but the floor cannot hold it
    have hN := H.normal_nonneg 0 h0
    have hF := H.slides_left 0 h0 hu
    have key : m * press l g (θ 0) (ω 0) + m * aₙ = contactCoeff r l μ (θ 0) * N 0 := by
      have h7 : m * α = l / r ^ 2 * (F 0 * sin (θ 0) - N 0 * cos (θ 0)) := by
        field_simp
        linear_combination h6
      rw [hF] at h7
      rw [press, contactCoeff]
      linear_combination h5 - l * cos (θ 0) * h7
    have hneg : aₙ = 0 := by
      refine le_antisymm ha ?_
      by_contra! hneg
      -- `y` would become negative
      have hv' : ∀ᶠ t in 𝓝[>] 0, v t < 0 := by
        have h7 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
          (h2.mono (Ioi_subset_Ici le_rfl)) |>.eventually_lt_const hneg
        filter_upwards [h7, self_mem_nhdsWithin] with t h8 h9
        rw [slope_def_field, hv, sub_zero, sub_zero] at h8
        by_contra! h10
        exact absurd (div_nonneg h10 (le_of_lt h9)) h8.not_ge
      obtain ⟨δ, hδ, K⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hv'
      have hδT : 0 < min δ T := lt_min hδ hT
      have hsub' {t : ℝ} (ht : t ∈ Ico 0 (min δ T)) : t ∈ Ico 0 T :=
        ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
      have hy' : StrictAntiOn y (Ico 0 (min δ T)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun t ht ↦ ?_) fun t ht ↦ ?_
        · exact (H.height t (hsub' ht)).continuousWithinAt.mono fun _ h ↦ h.1
        · rw [interior_Ico] at ht
          rw [((H.height t (hsub' (Ioo_subset_Ico_self ht))).hasDerivAt (Ici_mem_nhds ht.1)).deriv]
          exact K ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      obtain ⟨t, ht⟩ := nonempty_Ioo.2 hδT
      have h8 := hy' ⟨le_rfl, hδT⟩ (Ioo_subset_Ico_self ht) ht.1
      linarith [H.height_nonneg t (hsub' (Ioo_subset_Ico_self ht))]
    rw [hneg, mul_zero, add_zero] at key
    linarith [mul_pos hm hD, mul_nonpos_of_nonpos_of_nonneg hb hN]

/-- **Every state can be continued.** The body has its contact point on the floor, at an acute
angle, with any angular velocity `ω₀` and any velocity `(u₀, v₀)` of the contact point. Then there is a velocity jump that obeys the impulse laws and does not increase the kinetic energy,
and from the state after the jump a motion that obeys all the laws on a time interval of positive
length. The velocities jump only if the contact point hits the floor or if the state is paradoxical;
see `no_motion_of_paradox`. -/
theorem exists_jump_and_motion (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) (hμ : 0 ≤ μ)
    (h₀ : 0 < θ₀) (h₁ : θ₀ < π / 2) (ω₀ u₀ v₀ : ℝ) :
    ∃ Λt Λn ω' u' v', ImpulseStep m r l g μ θ₀ ω₀ u₀ v₀ 0 Λt Λn ω' u' v' ∧
      kineticEnergy m r l θ₀ ω' u' v' ≤ kineticEnergy m r l θ₀ ω₀ u₀ v₀ ∧
      ((ω' = ω₀ ∧ u' = u₀ ∧ v' = v₀) ∨ v₀ < 0 ∨ (v₀ = 0 ∧ u₀ < 0 ∧ contactCoeff r l μ θ₀ ≤ 0 ∧
        (0 < press l g θ₀ ω₀ ∨ press l g θ₀ ω₀ = 0 ∧ ω₀ < 0))) ∧
      ∃ θ ω u v y N F, ∃ T > 0, θ 0 = θ₀ ∧ ω 0 = ω' ∧ u 0 = u' ∧ v 0 = v' ∧ y 0 = 0 ∧
        ContactMotion m r l g μ θ ω u v y N F T := by
  have zero : ImpulseStep m r l g μ θ₀ ω₀ u₀ v₀ 0 0 0 ω₀ u₀ v₀ ∨ v₀ < 0 := by
    refine (le_or_gt 0 v₀).imp_left fun hv ↦ ?_
    exact ⟨by ring, by ring, by ring, le_rfl, hv, by ring, by simp, by simp, by simp⟩
  obtain hv | rfl | hv := lt_trichotomy v₀ 0
  · obtain ⟨Λt, Λn, ω', u', v', H⟩ := exists_impulseStep hm hr hμ l g θ₀ ω₀ u₀ v₀ 0
    have K := H.contactStep hm hr
    have hv' : v₀ - 0 * (g - l * sin θ₀ * ω₀ ^ 2) < 0 := by linarith
    have h2 := K.velocity_eq_zero hv'
    subst h2
    refine ⟨Λt, Λn, ω', u', 0, H, H.kineticEnergy_le hm, Or.inr (Or.inl hv),
      exists_motion_of_state hm hr hl hg hμ h₀ h₁ ω' u' fun hu hb ↦ absurd hb (not_le.2 ?_)⟩
    have h3 := (K.of_neg hv' hu).2.1
    rw [respN_add hm] at h3
    exact (div_pos_iff_of_pos_right hm).1 h3
  · by_cases hu : u₀ < 0 ∧ contactCoeff r l μ θ₀ ≤ 0 ∧
        (0 < press l g θ₀ ω₀ ∨ press l g θ₀ ω₀ = 0 ∧ ω₀ < 0)
    · obtain ⟨Λt, ω', H⟩ := exists_jump hm hr hl h₀ h₁
        ((contactCoeff_nonpos_iff hr hl h₀ h₁).1 hu.2.1) hu.1 g ω₀
      exact ⟨Λt, _, ω', 0, 0, H, H.kineticEnergy_le hm, Or.inr (Or.inr ⟨rfl, hu⟩),
        exists_motion_of_state hm hr hl hg hμ h₀ h₁ ω' 0 fun h ↦ absurd h (lt_irrefl _)⟩
    · refine ⟨0, 0, ω₀, u₀, 0, zero.resolve_right (lt_irrefl _), le_rfl, Or.inl ⟨rfl, rfl, rfl⟩,
        exists_motion_of_state hm hr hl hg hμ h₀ h₁ ω₀ u₀ fun h hb ↦ ?_⟩
      by_contra! h'
      refine hu ⟨h, hb, h'.1.lt_or_eq.imp_right fun h2 ↦ ⟨h2.symm, (h'.2 h2.symm).lt_of_ne ?_⟩⟩
      rintro rfl
      simp only [press, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero] at h2
      exact hg.ne h2
  · exact ⟨0, 0, ω₀, u₀, v₀, zero.resolve_right hv.not_gt, le_rfl, Or.inl ⟨rfl, rfl, rfl⟩,
      exists_motion_of_rising θ₀ ω₀ u₀ hv⟩

end LeanPainleve
