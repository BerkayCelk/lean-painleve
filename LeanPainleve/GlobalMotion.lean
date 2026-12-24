import LeanPainleve.SchemeLimit

/-!
# Existence of a motion for all time

**Theorem** (`exists_weakMotion`). For every mass, radius of gyration, friction coefficient and initial state
with the contact point on or above the floor, there is a motion for all times `t ≥ 0` in the sense of
`WeakMotion`. In particular the motion can be continued through every state of the Painlevé paradox.

For general systems this is a theorem of Stewart (1998). The proof here is for one body in the plane. The limit
of the time stepping solutions satisfies Coulomb's law because the sliding direction cannot turn within a
short time (`Steps.friction_right`).
-/

namespace LeanPainleve

open Real Set Filter Topology MeasureTheory

/-- The function with value `a` at `0` and derivative `f` for positive times, constant for negative
times. -/
noncomputable def primitive (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := a + ∫ s in (0 : ℝ)..max t 0, f s

theorem continuous_primitive {a : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) :
    Continuous (primitive a f) :=
  continuous_const.add ((intervalIntegral.continuous_primitive hf 0).comp
    (continuous_id.max continuous_const))

theorem hasDerivWithinAt_primitive {a : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousWithinAt f (Ici t) t) :
    HasDerivWithinAt (primitive a f) (f t) (Ici t) t := by
  have hm : StronglyMeasurableAtFilter f (𝓝[Ioi t] t) := by
    refine ⟨Ioc t (t + 1), Ioc_mem_nhdsGT (by linarith), ?_⟩
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
      (hf t (t + 1))).aestronglyMeasurable
  have h1 := intervalIntegral.integral_hasDerivWithinAt_right (hf 0 t) (s := Ici t) (t := Ioi t) hm
    (hc.mono Ioi_subset_Ici_self)
  refine (h1.const_add a).congr (fun s hs ↦ ?_) ?_
  · rw [primitive, max_eq_left (ht.trans hs)]
  · rw [primitive, max_eq_left ht]

theorem tendsto_mul_stepIndex_max {h : ℕ → ℝ} (hh : ∀ k, 0 < h k) (h0 : Tendsto h atTop (𝓝 0))
    (t : ℝ) : Tendsto (fun k ↦ h k * stepIndex (h k) t) atTop (𝓝 (max t 0)) := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht]; exact tendsto_mul_stepIndex hh h0 ht
  · rw [max_eq_right ht]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [stepIndex_neg (hh k) ht]; simp

theorem mul_stepIndex_le_max {h : ℝ} (hh : 0 < h) (t : ℝ) : h * stepIndex h t ≤ max t 0 := by
  rcases le_total 0 t with ht | ht
  · exact (mul_stepIndex_le hh ht).trans (le_max_left _ _)
  · rw [stepIndex_neg hh ht]; simp

/-- An inequality between right-continuous functions holds at `t` if it holds for some times directly after
`t`. -/
theorem le_of_frequently_right {f f' : ℝ → ℝ} {t : ℝ} (hf : ContinuousWithinAt f (Ici t) t)
    (hf' : ContinuousWithinAt f' (Ici t) t) (h : ∃ᶠ s in 𝓝[>] t, f s ≤ f' s) : f t ≤ f' t :=
  le_of_tendsto_of_tendsto_of_frequently (hf.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self))
    (hf'.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)) h

/-- The measure of `P` does not charge a set around whose points `P` is locally constant. -/
theorem ae_notMem_of_const {P : StieltjesFunction ℝ} {A : Set ℝ}
    (h : ∀ t ∈ A, ∃ a < t, ∃ b > t, P b = P a) : ∀ᵐ t ∂P.measure, t ∉ A := by
  refine measure_eq_zero_iff_ae_notMem.1 (measure_null_of_locally_null A fun t ht ↦ ?_)
  obtain ⟨a, ha, b, hb, hab⟩ := h t ht
  refine ⟨Ioc a b, mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds ha hb), ?_⟩
  rw [StieltjesFunction.measure_Ioc, hab, sub_self, ENNReal.ofReal_zero]

namespace SchemeLimit

variable {m r l g μ Y₀ θ₀ U₀ V₀ ω₀ : ℝ} {H : ℕ → ℝ} {Yk θk Uk Vk ωk Nk Fk : ℕ → ℕ → ℝ}
  {P S S' : StieltjesFunction ℝ} {ω : ℝ → ℝ} {D : Set ℝ}

/-- Vertical velocity of the centre of mass in the limit. -/
noncomputable def limV (m g V₀ : ℝ) (P : StieltjesFunction ℝ) (t : ℝ) : ℝ :=
  V₀ + P t / m - g * max t 0

/-- Horizontal velocity of the centre of mass in the limit. -/
noncomputable def limU (m μ U₀ : ℝ) (P S : StieltjesFunction ℝ) (t : ℝ) : ℝ :=
  U₀ + (S t - μ * P t) / m

theorem right_limV (t : ℝ) : ContinuousWithinAt (limV m g V₀ P) (Ici t) t :=
  (((P.right_continuous t).div_const m).const_add V₀).sub
    (continuous_const.mul (continuous_id.max continuous_const)).continuousWithinAt

theorem right_limU (t : ℝ) : ContinuousWithinAt (limU m μ U₀ P S) (Ici t) t :=
  (((S.right_continuous t).sub ((P.right_continuous t).const_mul μ)).div_const m).const_add U₀

theorem integrable_limV (a b : ℝ) : IntervalIntegrable (limV m g V₀ P) volume a b :=
  (intervalIntegrable_const.add (P.mono.intervalIntegrable.div_const m)).sub
    ((continuous_const.mul (continuous_id.max continuous_const)).intervalIntegrable a b)

variable (L : SchemeLimit m r l g μ Y₀ θ₀ U₀ V₀ ω₀ H Yk θk Uk Vk ωk Nk Fk P S S' ω D)

include L

theorem tendsto_limV (hm : 0 < m) {t : ℝ} (ht : t ∈ D) :
    Tendsto (fun k ↦ Vk k (stepIndex (H k) t)) atTop (𝓝 (limV m g V₀ P t)) := by
  refine ((((L.tendsto_P t ht).div_const m).const_add V₀).sub
    ((tendsto_mul_stepIndex_max L.pos L.tendsto_zero t).const_mul g)).congr fun k ↦ ?_
  have h1 := (L.steps k).sum_vertical (stepIndex (H k) t)
  rw [(L.initial k).2.2.2.1] at h1
  field_simp
  linarith

theorem tendsto_sum_F {t : ℝ} (ht : t ∈ D) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.range (stepIndex (H k) t), Fk k j) atTop (𝓝 (S t - μ * P t)) := by
  refine ((L.tendsto_S t ht).sub ((L.tendsto_P t ht).const_mul μ)).congr fun k ↦ ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum]; ring

theorem tendsto_limU (hm : 0 < m) {t : ℝ} (ht : t ∈ D) :
    Tendsto (fun k ↦ Uk k (stepIndex (H k) t)) atTop (𝓝 (limU m μ U₀ P S t)) := by
  refine (((L.tendsto_sum_F ht).div_const m).const_add U₀).congr fun k ↦ ?_
  have h1 := (L.steps k).sum_horizontal (stepIndex (H k) t)
  rw [(L.initial k).2.2.1] at h1
  field_simp
  linarith

theorem tendsto_primitive {a : ℕ → ℕ → ℝ} {f : ℝ → ℝ} (x : ℝ)
    (ha : ∀ T ≥ 0, ∃ B, ∀ k (i : ℕ), H k * i ≤ T → |a k i| ≤ B)
    (hf : ∀ t ∈ D, Tendsto (fun k ↦ a k (stepIndex (H k) t)) atTop (𝓝 (f t))) (t : ℝ) :
    Tendsto (fun k ↦ x + H k * ∑ i ∈ Finset.range (stepIndex (H k) t), a k i) atTop
      (𝓝 (primitive x f t)) := by
  have key {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun k ↦ x + H k * ∑ i ∈ Finset.range (stepIndex (H k) t),
      a k i) atTop (𝓝 (primitive x f t)) := by
    obtain ⟨B, hB⟩ := ha t ht
    rw [primitive, max_eq_left ht]
    exact (tendsto_step_sum L.pos L.tendsto_zero ht hB (L.ae.mono fun s hs _ ↦ hf s hs)).const_add x
  rcases le_total 0 t with ht | ht
  · exact key ht
  · have h1 := key le_rfl
    have h2 : primitive x f t = primitive x f 0 := by rw [primitive, primitive, max_eq_right ht, max_self]
    rw [h2]
    refine h1.congr fun k ↦ ?_
    rw [stepIndex_neg (L.pos k) ht, stepIndex_neg (L.pos k) le_rfl]

theorem tendsto_angle (t : ℝ) :
    Tendsto (fun k ↦ θk k (stepIndex (H k) t)) atTop (𝓝 (primitive θ₀ ω t)) := by
  refine (L.tendsto_primitive θ₀ (a := ωk) (fun T hT ↦ ?_) L.tendsto_ω t).congr fun k ↦ ?_
  · obtain ⟨B, -, hB⟩ := L.bound T hT
    exact ⟨B, fun k i hi ↦ (hB k i hi).2.1⟩
  · rw [(L.steps k).sum_angle, (L.initial k).2.1]

theorem tendsto_height (hm : 0 < m) (t : ℝ) :
    Tendsto (fun k ↦ Yk k (stepIndex (H k) t)) atTop (𝓝 (primitive Y₀ (limV m g V₀ P) t)) := by
  refine (L.tendsto_primitive Y₀ (a := Vk) (fun T hT ↦ ?_) (fun t ht ↦ L.tendsto_limV hm ht) t).congr
    fun k ↦ ?_
  · obtain ⟨B, -, hB⟩ := L.bound T hT
    exact ⟨B, fun k i hi ↦ (hB k i hi).1⟩
  · rw [(L.steps k).sum_height, (L.initial k).1]

theorem continuous_angle : Continuous (primitive θ₀ ω) := continuous_primitive L.integrable_ω

/-- The contact point is not below the floor. -/
theorem floor (hm : 0 < m) (hl : 0 ≤ l) (h0 : l * sin θ₀ ≤ Y₀) {t : ℝ} (ht : 0 ≤ t) :
    l * sin (primitive θ₀ ω t) ≤ primitive Y₀ (limV m g V₀ P) t := by
  obtain ⟨B, hB, hb⟩ := L.bound t ht
  have h1 : Tendsto (fun k ↦ Yk k (stepIndex (H k) t) - l * sin (θk k (stepIndex (H k) t))) atTop
      (𝓝 (primitive Y₀ (limV m g V₀ P) t - l * sin (primitive θ₀ ω t))) :=
    (L.tendsto_height hm t).sub (((continuous_sin.tendsto _).comp (L.tendsto_angle t)).const_mul l)
  have h2 : Tendsto (fun k ↦ -(H k * (B + l * B + l * B ^ 2 * t))) atTop (𝓝 0) := by
    simpa using (L.tendsto_zero.mul_const (B + l * B + l * B ^ 2 * t)).neg
  refine sub_nonneg.1 (le_of_tendsto_of_tendsto' h2 h1 fun k ↦ ?_)
  have hn := mul_stepIndex_le (L.pos k) ht
  have hi (i : ℕ) (h : i ≤ stepIndex (H k) t) : H k * i ≤ t :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (L.pos k).le).trans hn
  have h3 := (L.steps k).floor_bound (L.pos k).le hl (B := B + l * B) (w := B)
    (by rw [(L.initial k).1, (L.initial k).2.1]; exact h0) (n := stepIndex (H k) t)
    (fun i h ↦ by
      obtain ⟨b1, b2, -⟩ := hb k i (hi i h)
      refine (abs_sub _ _).trans (add_le_add b1 ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg hl]
      calc l * |cos (θk k i)| * |ωk k i| ≤ l * 1 * B := by gcongr; exact abs_cos_le_one _
        _ = l * B := by ring) fun i h ↦ (hb k i (hi i h)).2.1
  refine le_trans ?_ h3
  have : H k * (B + l * B + l * B ^ 2 * (H k * stepIndex (H k) t)) ≤
      H k * (B + l * B + l * B ^ 2 * t) := by
    have := (L.pos k).le
    gcongr
  linarith

/-- A short interval around `t`, at whose end a given quantity is still larger than `c`. -/
theorem window {t : ℝ} (ht : 0 ≤ t) {q : ℝ → ℝ} {qk : ℕ → ℕ → ℝ} (hq : ContinuousWithinAt q (Ici t) t)
    (hqk : ∀ s ∈ D, Tendsto (fun k ↦ qk k (stepIndex (H k) s)) atTop (𝓝 (q s))) {c : ℝ} (hc : c < q t)
    {δ : ℝ} (hδ : 0 < δ) : ∃ a ∈ D, ∃ b ∈ D, a < t ∧ t < b ∧ ∀ᶠ k in atTop,
      stepIndex (H k) a ≤ stepIndex (H k) b ∧
      H k * ((stepIndex (H k) b : ℝ) - stepIndex (H k) a) ≤ δ ∧ c ≤ qk k (stepIndex (H k) b) ∧
      ∀ i ≤ stepIndex (H k) b, H k * i ≤ t + 1 := by
  obtain ⟨a, ha, ha1, ha2⟩ := (L.left t).and_eventually
    (Ioo_mem_nhdsLT (show t - δ / 4 < t by linarith)) |>.exists
  have hq' := hq.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)
  obtain ⟨b, hb, ⟨hb1, hb2⟩, hb3⟩ := (L.right t).and_eventually
    ((Filter.Eventually.and (Ioo_mem_nhdsGT (show t < min (t + δ / 4) (t + 1) by
      rw [lt_min_iff]; constructor <;> linarith)) (hq'.eventually_const_lt hc))) |>.exists
  refine ⟨a, ha, b, hb, ha2, hb1, ?_⟩
  filter_upwards [(hqk b hb).eventually_const_lt hb3,
    L.tendsto_zero.eventually_lt_const (show 0 < δ / 4 by linarith)] with k h1 h2
  have hab : a ≤ b := (ha2.trans hb1).le
  have h3 := hb2.trans_le (min_le_left _ _)
  have h4 := hb2.trans_le (min_le_right _ _)
  refine ⟨stepIndex_mono (L.pos k) hab, ?_, h1.le, fun i hi ↦ ?_⟩
  · linarith [mul_stepIndex_sub_le (L.pos k) hab]
  · have h5 := mul_stepIndex_le (L.pos k) (ht.trans hb1.le)
    have h6 : H k * i ≤ H k * stepIndex (H k) b :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (L.pos k).le
    linarith

omit L in
/-- Sums over the time steps with zero terms in the window give a locally constant limit. -/
theorem eq_of_window {f : ℕ → ℕ → ℝ} {R : ℝ → ℝ}
    (hR : ∀ s ∈ D, Tendsto (fun k ↦ ∑ j ∈ Finset.range (stepIndex (H k) s), f k j) atTop (𝓝 (R s)))
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D)
    (h : ∀ᶠ k in atTop, stepIndex (H k) a ≤ stepIndex (H k) b ∧
      ∀ j, stepIndex (H k) a ≤ j → j < stepIndex (H k) b → f k j = 0) : R b = R a := by
  refine tendsto_nhds_unique (hR b hb) ((hR a ha).congr' ?_)
  filter_upwards [h] with k hk
  have := Finset.sum_Ico_eq_sub (f k) hk.1
  rw [Finset.sum_eq_zero fun j hj ↦ hk.2 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2] at this
  linarith

theorem right_side (t : ℝ) : ContinuousWithinAt
    (fun t ↦ limU m μ U₀ P S t + l * sin (primitive θ₀ ω t) * ω t) (Ici t) t :=
  (right_limU t).add (((continuous_sin.comp L.continuous_angle).const_mul l).continuousWithinAt.mul
    (L.right_ω t))

theorem right_normal (t : ℝ) : ContinuousWithinAt
    (fun t ↦ limV m g V₀ P t - l * cos (primitive θ₀ ω t) * ω t) (Ici t) t :=
  (right_limV t).sub (((continuous_cos.comp L.continuous_angle).const_mul l).continuousWithinAt.mul
    (L.right_ω t))

theorem tendsto_side (hm : 0 < m) {t : ℝ} (ht : t ∈ D) : Tendsto (fun k ↦ Uk k (stepIndex (H k) t) +
    l * sin (θk k (stepIndex (H k) t)) * ωk k (stepIndex (H k) t)) atTop
      (𝓝 (limU m μ U₀ P S t + l * sin (primitive θ₀ ω t) * ω t)) :=
  (L.tendsto_limU hm ht).add ((((continuous_sin.tendsto _).comp (L.tendsto_angle t)).const_mul l).mul
    (L.tendsto_ω t ht))

theorem tendsto_normal (hm : 0 < m) {t : ℝ} (ht : t ∈ D) :
    Tendsto (fun k ↦ Vk k (stepIndex (H k) t) -
      l * cos (θk k (stepIndex (H k) t)) * ωk k (stepIndex (H k) t)) atTop
        (𝓝 (limV m g V₀ P t - l * cos (primitive θ₀ ω t) * ω t)) :=
  (L.tendsto_limV hm ht).sub ((((continuous_cos.tendsto _).comp (L.tendsto_angle t)).const_mul l).mul
    (L.tendsto_ω t ht))

/-- While the contact point slides to the right, the friction is `-μ N`. -/
theorem const_of_right (hm : 0 < m) (hr : 0 < r) (hg : 0 ≤ g) (hl : 0 ≤ l) (hμ : 0 ≤ μ) {t : ℝ}
    (ht : 0 ≤ t) (hu : 0 < limU m μ U₀ P S t + l * sin (primitive θ₀ ω t) * ω t) :
    ∃ a < t, ∃ b > t, S b = S a := by
  obtain ⟨B, hB, hb⟩ := L.bound (t + 1) (by linarith)
  obtain ⟨C, hC, key⟩ := Steps.friction_right hm hr hg hl hμ hB hB
  obtain ⟨c, hc⟩ : ∃ c, c = (limU m μ U₀ P S t + l * sin (primitive θ₀ ω t) * ω t) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  have hδ : 0 < m * c / (C + 1) := by positivity
  obtain ⟨a, ha, b, hbD, h1, h2, h3⟩ := L.window ht (L.right_side t)
    (qk := fun k n ↦ Uk k n + l * sin (θk k n) * ωk k n) (fun s hs ↦ L.tendsto_side hm hs)
    (c := c) (by linarith) hδ
  refine ⟨a, h1, b, h2, eq_of_window L.tendsto_S ha hbD ?_⟩
  filter_upwards [h3] with k ⟨h4, h5, h6, h7⟩
  refine ⟨h4, fun j hj1 hj2 ↦ ?_⟩
  rw [key _ _ _ _ _ _ _ _ (L.steps k) (L.pos k).le _ _ c _ (fun i hi ↦ (hb k i (h7 i hi)).2.1)
    (hb k _ (h7 _ le_rfl)).2.2 h5 hδ.le ?_ h6 j hj1 hj2]
  · ring
  · rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    have : 0 < m * c := by positivity
    linarith

/-- While the contact point slides to the left, the friction is `μ N`. -/
theorem const_of_left (hm : 0 < m) (hr : 0 < r) (hg : 0 ≤ g) (hl : 0 ≤ l) (hμ : 0 ≤ μ) {t : ℝ}
    (ht : 0 ≤ t) (hu : limU m μ U₀ P S t + l * sin (primitive θ₀ ω t) * ω t < 0) :
    ∃ a < t, ∃ b > t, S' b = S' a := by
  obtain ⟨B, hB, hb⟩ := L.bound (t + 1) (by linarith)
  obtain ⟨C, hC, key⟩ := Steps.friction_right hm hr hg hl hμ hB hB
  obtain ⟨c, hc⟩ : ∃ c, c = -(limU m μ U₀ P S t + l * sin (primitive θ₀ ω t) * ω t) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  have hδ : 0 < m * c / (C + 1) := by positivity
  obtain ⟨a, ha, b, hbD, h1, h2, h3⟩ := L.window ht (L.right_side t).neg
    (qk := fun k n ↦ -(Uk k n + l * sin (θk k n) * ωk k n)) (fun s hs ↦ (L.tendsto_side hm hs).neg)
    (c := c) (by simp only [Pi.neg_apply]; linarith) hδ
  refine ⟨a, h1, b, h2, eq_of_window L.tendsto_S' ha hbD ?_⟩
  filter_upwards [h3] with k ⟨h4, h5, h6, h7⟩
  refine ⟨h4, fun j hj1 hj2 ↦ ?_⟩
  have h8 := key _ _ _ _ _ _ _ _ (L.steps k).mirror (L.pos k).le _ _ c _
    (fun i hi ↦ by rw [abs_neg]; exact (hb k i (h7 i hi)).2.1)
    (hb k _ (h7 _ le_rfl)).2.2 h5 hδ.le ?_ (by rw [sin_pi_sub]; linarith) j hj1 hj2
  · linarith
  · rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    have : 0 < m * c := by positivity
    linarith

/-- No normal force while the contact point moves upwards. -/
theorem const_of_up (hm : 0 < m) (hr : 0 < r) (hg : 0 ≤ g) (hl : 0 ≤ l) {t : ℝ}
    (ht : 0 ≤ t) (hv : 0 < limV m g V₀ P t - l * cos (primitive θ₀ ω t) * ω t) :
    ∃ a < t, ∃ b > t, P b = P a := by
  obtain ⟨B, hB, hb⟩ := L.bound (t + 1) (by linarith)
  obtain ⟨c, hc⟩ : ∃ c, c = (limV m g V₀ P t - l * cos (primitive θ₀ ω t) * ω t) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  have hK : 0 ≤ g + l * B ^ 2 := by positivity
  have hδ : 0 < c / (g + l * B ^ 2 + 1) := by positivity
  obtain ⟨a, ha, b, hbD, h1, h2, h3⟩ := L.window ht (L.right_normal t)
    (qk := fun k n ↦ Vk k n - l * cos (θk k n) * ωk k n) (fun s hs ↦ L.tendsto_normal hm hs)
    (c := c) (by linarith) hδ
  refine ⟨a, h1, b, h2, eq_of_window L.tendsto_P ha hbD ?_⟩
  filter_upwards [h3] with k ⟨h4, h5, h6, h7⟩
  refine ⟨h4, fun j hj1 hj2 ↦ ?_⟩
  refine (L.steps k).no_impulse hm hr (L.pos k).le hg hl (fun i hi ↦ (hb k i (h7 i hi)).2.1) ?_ h6 j
    hj1 hj2
  refine (mul_le_mul_of_nonneg_left h5 hK).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
  linarith

/-- No normal force while the contact point is above the floor. -/
theorem const_of_above (hm : 0 < m) (hl : 0 ≤ l) {t : ℝ} (ht : 0 ≤ t)
    (hy : l * sin (primitive θ₀ ω t) < primitive Y₀ (limV m g V₀ P) t) :
    ∃ a < t, ∃ b > t, P b = P a := by
  obtain ⟨B, hB, hb⟩ := L.bound (t + 1) (by linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun t ↦ primitive Y₀ (limV m g V₀ P) t -
    l * sin (primitive θ₀ ω t) := ⟨_, rfl⟩
  have hq0 : 0 < q t := by rw [hq]; exact sub_pos.2 hy
  have hδ : 0 < q t / 4 / (B + l * B + 1) := by positivity
  obtain ⟨a, ha, b, hbD, h1, h2, h3⟩ := L.window ht (q := q) (c := q t / 2)
    (by rw [hq]; exact ((continuous_primitive integrable_limV).sub
      ((continuous_sin.comp L.continuous_angle).const_mul l)).continuousWithinAt)
    (qk := fun k n ↦ Yk k n - l * sin (θk k n)) (fun s _ ↦ by
      rw [hq]
      exact (L.tendsto_height hm s).sub
        (((continuous_sin.tendsto _).comp (L.tendsto_angle s)).const_mul l)) (by linarith) hδ
  refine ⟨a, h1, b, h2, eq_of_window L.tendsto_P ha hbD ?_⟩
  filter_upwards [h3] with k ⟨h4, h5, h6, h7⟩
  refine ⟨h4, fun j hj1 hj2 ↦ (L.steps k).free j ?_⟩
  have h8 := (L.steps k).height_sub_le (L.pos k).le hl (Nat.succ_le_of_lt hj2)
    (fun i hi ↦ (hb k i (h7 i hi)).1) fun i hi ↦ (hb k i (h7 i hi)).2.1
  have h9 : (B + l * B) * (H k * ((stepIndex (H k) b : ℝ) - (j.succ : ℕ))) ≤ q t / 4 := by
    have e1 : (stepIndex (H k) a : ℝ) ≤ (j.succ : ℕ) := by exact_mod_cast hj1.trans j.le_succ
    have e2 : H k * ((stepIndex (H k) b : ℝ) - (j.succ : ℕ)) ≤ q t / 4 / (B + l * B + 1) :=
      (mul_le_mul_of_nonneg_left (by linarith) (L.pos k).le).trans h5
    refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have h10 := (abs_le.1 (h8.trans h9)).2
  have h11 : j.succ = j + 1 := rfl
  rw [h11] at h10
  linarith

/-- The angle is Lipschitz continuous in bounded time. -/
theorem angle_lipschitz {T B : ℝ} (hb : ∀ k (i : ℕ), H k * i ≤ T → |ωk k i| ≤ B) (hB : 0 ≤ B)
    (hT : 0 ≤ T) {a b : ℝ} (hab : a ≤ b) (hbT : b ≤ T) :
    |primitive θ₀ ω b - primitive θ₀ ω a| ≤ B * (b - a) := by
  have h1 := ((L.tendsto_angle b).sub (L.tendsto_angle a)).abs
  have h2 : Tendsto (fun k ↦ B * (b - a + H k)) atTop (𝓝 (B * (b - a))) := by
    simpa using (L.tendsto_zero.const_add (b - a)).const_mul B
  refine le_of_tendsto_of_tendsto' h1 h2 fun k ↦ ?_
  refine ((L.steps k).angle_sub_le (L.pos k).le (stepIndex_mono (L.pos k) hab) fun i hi ↦
    hb k i ?_).trans (mul_le_mul_of_nonneg_left (mul_stepIndex_sub_le (L.pos k) hab) hB)
  refine (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (L.pos k).le).trans
    ((mul_stepIndex_le_max (L.pos k) b).trans (max_le hbT hT))

/-- The angular momentum changes in a short time as if the angle were constant. -/
theorem moment_increment (hl : 0 ≤ l) {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hb : ∀ k (i : ℕ), H k * i ≤ T → |ωk k i| ≤ B) {a b : ℝ} (hab : a ≤ b) (hbT : b < T) :
    |m * r ^ 2 * (ω b - ω a) - l * (sin (primitive θ₀ ω a) * ((S b - μ * P b) - (S a - μ * P a)) -
      cos (primitive θ₀ ω a) * (P b - P a))| ≤ l * (1 + μ) * (B * (b - a)) * (P b - P a) := by
  have h1 {a b : ℝ} (ha : a ∈ D) (hbD : b ∈ D) (hab : a ≤ b) (hbT : b ≤ T) :
      |m * r ^ 2 * (ω b - ω a) - l * (sin (primitive θ₀ ω a) * ((S b - μ * P b) - (S a - μ * P a)) -
        cos (primitive θ₀ ω a) * (P b - P a))| ≤ l * (1 + μ) * (B * (b - a)) * (P b - P a) := by
    have e1 := (((L.tendsto_ω b hbD).sub (L.tendsto_ω a ha)).const_mul (m * r ^ 2)).sub
      ((((((continuous_sin.tendsto _).comp (L.tendsto_angle a)).mul
        ((L.tendsto_sum_F hbD).sub (L.tendsto_sum_F ha))).sub
        (((continuous_cos.tendsto _).comp (L.tendsto_angle a)).mul
          ((L.tendsto_P b hbD).sub (L.tendsto_P a ha))))).const_mul l) |>.abs
    have e2 : Tendsto (fun k ↦ l * (1 + μ) * (B * (b - a + H k)) *
        (∑ i ∈ Finset.range (stepIndex (H k) b), Nk k i -
          ∑ i ∈ Finset.range (stepIndex (H k) a), Nk k i)) atTop
        (𝓝 (l * (1 + μ) * (B * (b - a)) * (P b - P a))) := by
      have e3 : Tendsto (fun k ↦ b - a + H k) atTop (𝓝 (b - a)) := by
        simpa using L.tendsto_zero.const_add (b - a)
      exact ((e3.const_mul B).const_mul _).mul ((L.tendsto_P b hbD).sub (L.tendsto_P a ha))
    refine le_of_tendsto_of_tendsto' e1 e2 fun k ↦ ?_
    refine (L.steps k).moment_sub_le hl (stepIndex_mono (L.pos k) hab) fun i hi ↦ ?_
    have hi := Finset.mem_Icc.1 hi
    have h0 := mul_stepIndex_le_max (L.pos k) b
    have h00 : H k * (i : ℝ) ≤ H k * stepIndex (H k) b :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hi.2) (L.pos k).le
    refine ((L.steps k).angle_sub_le (L.pos k).le hi.1 fun j hj ↦ hb k j ?_).trans ?_
    · refine (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.trans hi.2) (L.pos k).le).trans
        (h0.trans (max_le hbT hT))
    · refine mul_le_mul_of_nonneg_left ?_ hB
      linarith [mul_stepIndex_sub_le (L.pos k) hab]
  have hrc (t : ℝ) := L.right_ω t
  have hrP (t : ℝ) := P.right_continuous t
  have hrS (t : ℝ) := S.right_continuous t
  have hs := continuous_sin.comp L.continuous_angle
  have hc := continuous_cos.comp L.continuous_angle
  -- extend first the end and then the beginning of the interval
  have h2 {a : ℝ} (ha : a ∈ D) (hab : a ≤ b) :
      |m * r ^ 2 * (ω b - ω a) - l * (sin (primitive θ₀ ω a) * ((S b - μ * P b) - (S a - μ * P a)) -
        cos (primitive θ₀ ω a) * (P b - P a))| ≤ l * (1 + μ) * (B * (b - a)) * (P b - P a) := by
    refine le_of_frequently_right (f := fun b ↦ |m * r ^ 2 * (ω b - ω a) - l * (sin (primitive θ₀ ω a) *
      ((S b - μ * P b) - (S a - μ * P a)) - cos (primitive θ₀ ω a) * (P b - P a))|)
      (f' := fun b ↦ l * (1 + μ) * (B * (b - a)) * (P b - P a)) ?_ ?_ ?_
    · exact ((((hrc b).sub_const _).const_mul _).sub ((((((hrS b).sub ((hrP b).const_mul μ)).sub_const
        _).const_mul _).sub (((hrP b).sub_const _).const_mul _)).const_mul l)).abs
    · exact (((continuousWithinAt_id.sub_const a).const_mul B).const_mul _).mul ((hrP b).sub_const _)
    · refine ((L.right b).and_eventually (Ioo_mem_nhdsGT hbT)).mono fun s hs ↦ ?_
      exact h1 ha hs.1 (hab.trans hs.2.1.le) hs.2.2.le
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · refine le_of_frequently_right (f := fun a ↦ |m * r ^ 2 * (ω b - ω a) - l * (sin (primitive θ₀ ω a) *
      ((S b - μ * P b) - (S a - μ * P a)) - cos (primitive θ₀ ω a) * (P b - P a))|)
      (f' := fun a ↦ l * (1 + μ) * (B * (b - a)) * (P b - P a)) ?_ ?_ ?_
    · exact ((((hrc a).const_sub _).const_mul _).sub (((hs.continuousWithinAt.mul
        (((hrS a).sub ((hrP a).const_mul μ)).const_sub _)).sub
          (hc.continuousWithinAt.mul ((hrP a).const_sub _))).const_mul l)).abs
    · exact (((continuousWithinAt_id.const_sub b).const_mul B).const_mul _).mul ((hrP a).const_sub _)
    · refine ((L.right a).and_eventually (Ioo_mem_nhdsGT hlt)).mono fun s hs ↦ ?_
      exact h2 hs.1 hs.2.2.le

end SchemeLimit

open SchemeLimit in
/-- **A motion exists for all time**, for every body, every friction coefficient and every initial state with
the contact point on or above the floor. It satisfies Newton's and Euler's laws, unilateral contact,
Coulomb's law and the law of inelastic impact, also in the states of the Painlevé paradox. -/
theorem exists_weakMotion {m r l g μ : ℝ} (hm : 0 < m) (hr : 0 < r) (hl : 0 ≤ l) (hg : 0 ≤ g)
    (hμ : 0 ≤ μ) {Y₀ θ₀ : ℝ} (h0 : l * sin θ₀ ≤ Y₀) (U₀ V₀ ω₀ : ℝ) :
    ∃ Y θ U V ω f Λ, WeakMotion m r l g μ Y₀ θ₀ U₀ V₀ ω₀ Y θ U V ω f Λ := by
  obtain ⟨H, Yk, θk, Uk, Vk, ωk, Nk, Fk, P, S, S', ω, D, L⟩ :=
    exists_schemeLimit hm hr hg hl hμ Y₀ θ₀ U₀ V₀ ω₀
  obtain ⟨f, hfm, hfb, hfi, hfr, hfl⟩ := exists_density hμ L.sum_eq
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = primitive θ₀ ω := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = limV m g V₀ P := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = limU m μ U₀ P S := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = primitive Y₀ V := ⟨_, rfl⟩
  have hθc : Continuous θ := by rw [hθ]; exact L.continuous_angle
  have hVi (a b) : IntervalIntegrable V volume a b := by rw [hV]; exact integrable_limV a b
  -- no force before the time `0`
  have hstart : P.measure (Iio 0) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (ae_notMem_of_const fun t ht ↦ ?_)
    have ht : t < 0 := ht
    exact ⟨t - 1, by linarith, t / 2, by linarith, by
      rw [(L.neg (t / 2) (by linarith)).1, (L.neg (t - 1) (by linarith)).1]⟩
  have hpos : ∀ᵐ t ∂P.measure, 0 ≤ t :=
    (measure_eq_zero_iff_ae_notMem.1 hstart).mono fun t ht ↦ not_lt.1 ht
  have hset {t : ℝ} (ht : 0 ≤ t) : (Icc 0 t : Set ℝ) =ᵐ[P.measure] Ioc (-1) t := by
    filter_upwards [hpos] with s hs
    refine ⟨fun h ↦ ⟨by linarith [h.1], h.2⟩, fun h ↦ ⟨hs, h.2⟩⟩
  have hP1 : P (-1) = 0 := (L.neg (-1) (by norm_num)).1
  have hS1 : S (-1) = 0 := (L.neg (-1) (by norm_num)).2.1
  have hω1 : ω (-1) = ω₀ := (L.neg (-1) (by norm_num)).2.2
  have hfin (a b : ℝ) : P.measure (Ioc a b) ≠ ⊤ := by
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
  have hreal {a b : ℝ} (hab : a ≤ b) : P.measure.real (Ioc a b) = P b - P a := by
    rw [measureReal_def, StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (P.mono hab))]
  -- the contact point
  have hy : ∀ t ≥ 0, l * sin (θ t) ≤ Y t := fun t ht ↦ by
    rw [hθ, hY, hV]; exact L.floor hm hl h0 ht
  have hcontact : ∀ᵐ t ∂P.measure, Y t = l * sin (θ t) ∧ V t = l * cos (θ t) * ω t := by
    have h1 := ae_notMem_of_const (P := P) (A := {t | 0 ≤ t ∧ l * sin (θ t) < Y t}) fun t ht ↦ by
      rw [hθ, hY, hV] at ht
      exact L.const_of_above hm hl ht.1 ht.2
    have h2 := ae_notMem_of_const (P := P) (A := {t | 0 ≤ t ∧ 0 < V t - l * cos (θ t) * ω t})
      fun t ht ↦ by
        rw [hθ, hV] at ht
        exact L.const_of_up hm hr hg hl ht.1 ht.2
    filter_upwards [h1, h2, hpos] with t h3 h4 ht
    have h5 : Y t = l * sin (θ t) := le_antisymm (not_lt.1 fun h ↦ h3 ⟨ht, h⟩) (hy t ht)
    have h6 : V t - l * cos (θ t) * ω t ≤ 0 := not_lt.1 fun h ↦ h4 ⟨ht, h⟩
    refine ⟨h5, sub_eq_zero.1 (le_antisymm h6 ?_)⟩
    -- otherwise the contact point goes below the floor
    by_contra! h7
    have d1 : HasDerivWithinAt Y (V t) (Ici t) t := by
      rw [hY]; exact hasDerivWithinAt_primitive hVi ht (by rw [hV]; exact right_limV t)
    have d2 : HasDerivWithinAt θ (ω t) (Ici t) t := by
      rw [hθ]; exact hasDerivWithinAt_primitive L.integrable_ω ht (L.right_ω t)
    have d3 : HasDerivWithinAt (fun t ↦ Y t - l * sin (θ t)) (V t - l * cos (θ t) * ω t) (Ici t) t :=
      (d1.fun_sub (d2.sin.const_mul l)).congr_deriv (by ring)
    have d4 := (hasDerivWithinAt_iff_tendsto_slope.1 d3).eventually_lt_const h7
    rw [Ici_sdiff_left] at d4
    obtain ⟨s, hs1, hs2⟩ := (d4.and self_mem_nhdsWithin).exists
    have hs2 : t < s := hs2
    rw [slope_def_field, h5, sub_self, sub_zero, div_lt_iff₀ (by linarith), zero_mul] at hs1
    linarith [hy s (ht.trans hs2.le)]
  -- the moment
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s ↦ l * (f s * sin (θ s) - cos (θ s)) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact ((hfm.mul (continuous_sin.comp hθc).measurable).sub
      (continuous_cos.comp hθc).measurable).const_mul l
  have hfs : ∀ᵐ s ∂P.measure, ∀ x y : ℝ, |f s * x - y| ≤ μ * |x| + |y| := by
    filter_upwards [hfb] with s hs x y
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]; gcongr
  have hGi (a b : ℝ) : IntegrableOn G (Ioc a b) P.measure := by
    refine Measure.integrableOn_of_bounded (M := l * (1 + μ)) (hfin a b) hGm.aestronglyMeasurable
      (ae_restrict_of_ae ?_)
    filter_upwards [hfs] with s hs
    rw [hG, norm_eq_abs, abs_mul, abs_of_nonneg hl]
    have h1 : μ * |sin (θ s)| ≤ μ * 1 := by gcongr; exact abs_sin_le_one _
    have := hs (sin (θ s)) (cos (θ s))
    gcongr
    linarith [abs_cos_le_one (θ s)]
  have hfint (a b : ℝ) : IntegrableOn f (Ioc a b) P.measure :=
    Measure.integrableOn_of_bounded (M := μ) (hfin a b) hfm.aestronglyMeasurable (ae_restrict_of_ae hfb)
  have hmoment (t : ℝ) (ht : 0 ≤ t) :
      m * r ^ 2 * (ω t - ω₀) = ∫ s in Ioc (-1) t, G s ∂P.measure := by
    obtain ⟨B, hB, hb⟩ := L.bound (t + 1) (by linarith)
    have hb' : ∀ k (i : ℕ), H k * i ≤ t + 1 → |ωk k i| ≤ B := fun k i hi ↦ (hb k i hi).2.1
    have key := eq_of_increments_le (D := fun t ↦ m * r ^ 2 * ω t - ∫ s in Ioc (-1) t, G s ∂P.measure)
      (G := P) (C := 2 * (l * (1 + μ) * B)) (s := -1) (t := t) (by linarith) fun a b ha hab hbt ↦ by
        have e1 := L.moment_increment hl (by linarith) hB hb' hab (by linarith)
        rw [← hθ] at e1
        have e2 : ∫ s in Ioc (-1) b, G s ∂P.measure = ∫ s in Ioc (-1) a, G s ∂P.measure +
            ∫ s in Ioc a b, G s ∂P.measure := by
          rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hGi _ _)
            (hGi _ _), Ioc_union_Ioc_eq_Ioc ha hab]
        have e3 : ∫ s in Ioc a b, G s ∂P.measure - l * (sin (θ a) * ((S b - μ * P b) -
            (S a - μ * P a)) - cos (θ a) * (P b - P a)) =
            ∫ s in Ioc a b, (G s - l * (sin (θ a) * f s - cos (θ a))) ∂P.measure := by
          have i1 : IntegrableOn (fun s ↦ sin (θ a) * f s) (Ioc a b) P.measure :=
            (hfint a b).const_mul _
          have i2 : IntegrableOn (fun _ ↦ cos (θ a)) (Ioc a b) P.measure :=
            integrableOn_const (hfin a b)
          have i3 : IntegrableOn (fun s ↦ l * (sin (θ a) * f s - cos (θ a))) (Ioc a b) P.measure :=
            (i1.sub i2).const_mul l
          rw [integral_sub (hGi a b) i3, integral_const_mul, integral_sub i1 i2, integral_const_mul, hfi a b hab, setIntegral_const, hreal hab,
            smul_eq_mul]
          ring
        have e4 : |∫ s in Ioc a b, (G s - l * (sin (θ a) * f s - cos (θ a))) ∂P.measure| ≤
            l * (1 + μ) * (B * (b - a)) * (P b - P a) := by
          rw [← hreal hab, ← norm_eq_abs]
          refine norm_setIntegral_le_of_norm_le_const_ae' (hfin a b).lt_top ?_
          filter_upwards [hfs] with s hs hsab
          have j1 : |θ s - θ a| ≤ B * (b - a) := by
            rw [hθ]
            refine (L.angle_lipschitz hb' hB (by linarith) hsab.1.le (by linarith [hsab.2])).trans ?_
            gcongr; exact hsab.2
          have j2 : G s - l * (sin (θ a) * f s - cos (θ a)) =
              l * (f s * (sin (θ s) - sin (θ a)) - (cos (θ s) - cos (θ a))) := by rw [hG]; ring
          rw [j2, norm_eq_abs, abs_mul, abs_of_nonneg hl, mul_assoc]
          gcongr
          refine (hs _ _).trans ?_
          have j3 := (Steps.abs_sin_sub_le (θ s) (θ a)).trans j1
          have j4 := (Steps.abs_cos_sub_le (θ s) (θ a)).trans j1
          have j5 := mul_le_mul_of_nonneg_left j3 hμ
          linarith
        rw [← e3] at e4
        have e5 : m * r ^ 2 * ω b - ∫ s in Ioc (-1) b, G s ∂P.measure -
            (m * r ^ 2 * ω a - ∫ s in Ioc (-1) a, G s ∂P.measure) =
            (m * r ^ 2 * (ω b - ω a) - l * (sin (θ a) * ((S b - μ * P b) - (S a - μ * P a)) -
              cos (θ a) * (P b - P a))) - (∫ s in Ioc a b, G s ∂P.measure - l * (sin (θ a) *
              ((S b - μ * P b) - (S a - μ * P a)) - cos (θ a) * (P b - P a))) := by rw [e2]; ring
        rw [e5]
        refine (abs_sub _ _).trans ?_
        linarith
    simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero, hω1] at key
    linarith
  have hprim {a : ℝ} {q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
      primitive a q t = a + ∫ s in (0 : ℝ)..t, q s := by rw [primitive, max_eq_left ht]
  refine ⟨Y, θ, U, V, ω, f, P.measure, ?_⟩
  refine ⟨inferInstance, hfm, hstart, fun t _ ↦ hVi 0 t, fun t _ ↦ L.integrable_ω 0 t,
    fun t ht ↦ by rw [hY, hprim ht], fun t ht ↦ by rw [hθ, hprim ht], fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_, hy, hcontact, hfb, ?_, ?_⟩
  · rw [setIntegral_congr_set (hset ht), hfi _ _ (by linarith), hP1, hS1, hU, limU]
    field_simp
    ring
  · rw [measureReal_congr (hset ht), hreal (by linarith), hP1, hV, limV, max_eq_left ht]
    field_simp
    ring
  · rw [hmoment t ht, setIntegral_congr_set (hset ht), hG]
  · have h1 := hfr {t | 0 ≤ t ∧ 0 < U t + l * sin (θ t) * ω t} fun t ht ↦ by
      rw [hθ, hU] at ht
      exact L.const_of_right hm hr hg hl hμ ht.1 ht.2
    filter_upwards [h1, hpos] with t h2 ht hu using h2 ⟨ht, hu⟩
  · have h1 := hfl {t | 0 ≤ t ∧ U t + l * sin (θ t) * ω t < 0} fun t ht ↦ by
      rw [hθ, hU] at ht
      exact L.const_of_left hm hr hg hl hμ ht.1 ht.2
    filter_upwards [h1, hpos] with t h2 ht hu using h2 ⟨ht, hu⟩

end LeanPainleve
