import Mathlib

/-!
# Motions with impacts, for all time

The contact force of a rigid body is not a function of time in general: at an impact the velocity jumps.
As in Moreau's and Stewart's formulation the normal force is a measure `Λ` on the time axis, and the
friction force has a density `f` with respect to it. One definition covers free flight, sliding,
sticking, impacts, and impulses without collision.

`Y` is the height of the centre of mass, `U` and `V` are its velocities, `θ` is the angle and `ω` the
angular velocity. At an impact `U t`, `V t`, `ω t` are the values after the impact.
-/

namespace LeanPainleve

open Real Set Filter Topology MeasureTheory

/-- Motion of the body for all times `t ≥ 0` with Coulomb friction and inelastic impacts. The initial
velocities are those before a possible impact at the time `0`. -/
structure WeakMotion (m r l g μ Y₀ θ₀ U₀ V₀ ω₀ : ℝ) (Y θ U V ω f : ℝ → ℝ) (Λ : Measure ℝ) :
    Prop where
  locallyFinite : IsLocallyFiniteMeasure Λ
  measurable : Measurable f
  /-- No contact force before the time `0`. -/
  start : Λ (Iio 0) = 0
  integrable_V : ∀ t ≥ 0, IntervalIntegrable V volume 0 t
  integrable_ω : ∀ t ≥ 0, IntervalIntegrable ω volume 0 t
  height : ∀ t ≥ 0, Y t = Y₀ + ∫ s in (0 : ℝ)..t, V s
  angle : ∀ t ≥ 0, θ t = θ₀ + ∫ s in (0 : ℝ)..t, ω s
  /-- Newton's law. -/
  horizontal : ∀ t ≥ 0, m * (U t - U₀) = ∫ s in Icc 0 t, f s ∂Λ
  vertical : ∀ t ≥ 0, m * (V t - V₀) = Λ.real (Icc 0 t) - m * g * t
  /-- Euler's law for the moment about the centre of mass. -/
  moment : ∀ t ≥ 0, m * r ^ 2 * (ω t - ω₀) =
    ∫ s in Icc 0 t, l * (f s * sin (θ s) - cos (θ s)) ∂Λ
  /-- The contact point is not below the floor. -/
  floor : ∀ t ≥ 0, l * sin (θ t) ≤ Y t
  /-- A contact force acts only while the contact point is on the floor and does not leave it. -/
  contact : ∀ᵐ t ∂Λ, Y t = l * sin (θ t) ∧ V t = l * cos (θ t) * ω t
  /-- Coulomb's law. -/
  cone : ∀ᵐ t ∂Λ, |f t| ≤ μ
  slides_right : ∀ᵐ t ∂Λ, 0 < U t + l * sin (θ t) * ω t → f t = -μ
  slides_left : ∀ᵐ t ∂Λ, U t + l * sin (θ t) * ω t < 0 → f t = μ

/-! ### Tools for the limit -/

/-- **Helly's selection theorem** for countably many quantities: bounded sequences of monotone functions have a
common subsequence that converges at every point where the limit is continuous. -/
theorem exists_monotone_limit {ι : Type*} [Countable ι] {F : ℕ → ι → ℝ → ℝ}
    (hF : ∀ k i, Monotone (F k i)) (hb : ∀ i t, ∃ C, ∀ k, |F k i t| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ι → ℝ → ℝ, (∀ i, Monotone (G i)) ∧
      (∀ i t, ContinuousWithinAt (G i) (Ici t) t) ∧
      ∀ i t, ContinuousAt (G i) t → Tendsto (fun k ↦ F (φ k) i t) atTop (𝓝 (G i t)) := by
  choose C hC using hb
  have hK : IsCompact (univ.pi fun p : ι × ℚ ↦ Icc (-C p.1 p.2) (C p.1 p.2)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨L, -, φ, hφ, hL⟩ := hK.tendsto_subseq (x := fun k (p : ι × ℚ) ↦ F k p.1 p.2)
    fun k p _ ↦ abs_le.1 (hC p.1 p.2 k)
  have hL' (i) (q : ℚ) : Tendsto (fun k ↦ F (φ k) i q) atTop (𝓝 (L (i, q))) :=
    (tendsto_pi_nhds.1 hL) (i, q)
  have hmono (i) {p q : ℚ} (h : p ≤ q) : L (i, p) ≤ L (i, q) :=
    le_of_tendsto_of_tendsto' (hL' i p) (hL' i q) fun k ↦ hF _ _ (by exact_mod_cast h)
  obtain ⟨G, hG⟩ : ∃ G : ι → ℝ → ℝ, G = fun i (t : ℝ) ↦ ⨅ q : {q : ℚ // t < q}, L (i, q) := ⟨_, rfl⟩
  have hne (t : ℝ) : Nonempty {q : ℚ // t < q} := by
    obtain ⟨q, hq⟩ := exists_rat_gt t
    exact ⟨⟨q, hq⟩⟩
  have hbd (i) (t : ℝ) : BddBelow (range fun q : {q : ℚ // t < q} ↦ L (i, q)) := by
    obtain ⟨p, hp⟩ := exists_rat_lt t
    refine ⟨L (i, p), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hmono i (by exact_mod_cast (hp.trans q.2).le)
  have hle (i) {t : ℝ} {q : ℚ} (h : t < q) : G i t ≤ L (i, q) := by
    rw [hG]; exact ciInf_le (hbd i t) ⟨q, h⟩
  have hge (i) {t : ℝ} {q : ℚ} (h : (q : ℝ) ≤ t) : L (i, q) ≤ G i t := by
    rw [hG]
    have := hne t
    exact le_ciInf fun p ↦ hmono i (by exact_mod_cast (h.trans_lt p.2).le)
  have hlt (i) {t c : ℝ} (h : G i t < c) : ∃ q : ℚ, t < q ∧ L (i, q) < c := by
    rw [hG] at h
    have := hne t
    obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt h
    exact ⟨q, q.2, hq⟩
  have hGm (i) : Monotone (G i) := by
    intro s t hst
    refine le_of_forall_gt fun c hc ↦ ?_
    obtain ⟨q, h1, h2⟩ := hlt i hc
    exact (hle i (hst.trans_lt h1)).trans_lt h2
  refine ⟨φ, hφ, G, hGm, fun i t ↦ ?_, fun i t ht ↦ ?_⟩
  · refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (hGm i hs)
    · obtain ⟨q, h1, h2⟩ := hlt i hc
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h1)] with s hs
      exact (hle i hs).trans_lt h2
  · refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (ht.eventually_const_lt hc)
      obtain ⟨q, h2, h3⟩ := exists_rat_btwn (show t - δ / 2 < t by linarith)
      have h4 : c < L (i, q) := (h1 (y := t - δ / 2) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).trans_le (hle i h2)
      filter_upwards [(hL' i q).eventually_const_lt h4] with k hk
      exact hk.trans_le (hF _ _ h3.le)
    · obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (ht.eventually_lt_const hc)
      obtain ⟨q, h2, h3⟩ := exists_rat_btwn (show t < t + δ / 2 by linarith)
      have h4 : L (i, q) < c := (hge i le_rfl).trans_lt (h1 (y := q) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
      filter_upwards [(hL' i q).eventually_lt_const h4] with k hk
      exact (hF _ _ h2.le).trans_lt hk

/-- A function whose increments are bounded by the product of the increments of the time and of a monotone
function is constant. -/
theorem eq_of_increments_le {D G : ℝ → ℝ} {C : ℝ} {s t : ℝ} (hst : s ≤ t)
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t → |D b - D a| ≤ C * (b - a) * (G b - G a)) : D t = D s := by
  have key (n : ℕ) : |D t - D s| ≤ C * (t - s) * (G t - G s) / (n + 1) := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun i : ℕ ↦ s + (i : ℝ) * ((t - s) / (n + 1)) := ⟨_, rfl⟩
    have h0 : x 0 = s := by rw [hx]; simp
    have h1 : x (n + 1) = t := by rw [hx]; push_cast; field_simp; ring
    have hd : 0 ≤ (t - s) / (n + 1) := div_nonneg (by linarith) hn.le
    have hstep (i) : x (i + 1) - x i = (t - s) / (n + 1) := by rw [hx]; push_cast; ring
    have hm : Monotone x := monotone_nat_of_le_succ fun i ↦ by linarith [hstep i]
    rw [← h0, ← h1, ← Finset.sum_range_sub (fun i ↦ D (x i))]
    calc |∑ i ∈ Finset.range (n + 1), (D (x (i + 1)) - D (x i))|
        ≤ ∑ i ∈ Finset.range (n + 1), |D (x (i + 1)) - D (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1), C * ((t - s) / (n + 1)) * (G (x (i + 1)) - G (x i)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← hstep i]
          refine h _ _ (h0 ▸ hm (Nat.zero_le i)) (hm i.le_succ) (h1 ▸ hm ?_)
          have := Finset.mem_range.1 hi; omega
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ G (x i)), h0, h1]; ring
  have h2 : Tendsto (fun n : ℕ ↦ C * (t - s) * (G t - G s) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h3 := ge_of_tendsto' h2 key
  linarith [abs_nonpos_iff.1 h3]

/-- Number of time steps of length `h` up to the time `t`. -/
noncomputable def stepIndex (h t : ℝ) : ℕ := ⌊t / h⌋₊

theorem stepIndex_mono {h : ℝ} (hh : 0 < h) : Monotone (stepIndex h) := fun _ _ hst ↦
  Nat.floor_mono (by gcongr)

theorem stepIndex_neg {h t : ℝ} (hh : 0 < h) (ht : t ≤ 0) : stepIndex h t = 0 :=
  Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hh.le)

theorem mul_stepIndex_le {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) : h * stepIndex h t ≤ t := by
  have := Nat.floor_le (div_nonneg ht hh.le)
  rw [stepIndex]
  calc h * (⌊t / h⌋₊ : ℝ) ≤ h * (t / h) := by gcongr
    _ = t := by field_simp

theorem lt_mul_stepIndex {h t : ℝ} (hh : 0 < h) : t < h * stepIndex h t + h := by
  have := Nat.lt_floor_add_one (t / h)
  rw [div_lt_iff₀ hh] at this
  rw [stepIndex]; linarith

/-- The time between two indices. -/
theorem mul_stepIndex_sub_le {h s t : ℝ} (hh : 0 < h) (hst : s ≤ t) :
    h * ((stepIndex h t : ℝ) - stepIndex h s) ≤ t - s + h := by
  rcases le_or_gt 0 t with ht | ht
  · linarith [mul_stepIndex_le hh ht, lt_mul_stepIndex (t := s) hh]
  · rw [stepIndex_neg hh ht.le, stepIndex_neg hh (hst.trans ht.le)]
    simp; linarith

theorem tendsto_mul_stepIndex {h : ℕ → ℝ} (hh : ∀ k, 0 < h k) (h0 : Tendsto h atTop (𝓝 0)) {t : ℝ}
    (ht : 0 ≤ t) : Tendsto (fun k ↦ h k * stepIndex (h k) t) atTop (𝓝 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k ↦ t - h k) ?_ tendsto_const_nhds
    (fun k ↦ ?_) fun k ↦ mul_stepIndex_le (hh k) ht
  · simpa using h0.const_sub t
  · have := lt_mul_stepIndex (t := t) (hh k)
    simp only; linarith

theorem measurable_step (h : ℝ) (a : ℕ → ℝ) : Measurable fun s ↦ a (stepIndex h s) :=
  (measurable_from_nat (f := a)).comp (Nat.measurable_floor.comp (measurable_id.div_const h))

theorem integral_step {h : ℝ} (hh : 0 < h) (a : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (fun s ↦ a (stepIndex h s)) volume 0 (h * n) ∧
      ∫ s in (0 : ℝ)..(h * n), a (stepIndex h s) = h * ∑ i ∈ Finset.range n, a i := by
  have hs (i : ℕ) : EqOn (fun _ ↦ a i) (fun s ↦ a (stepIndex h s)) (Ioo (h * i) (h * (i + 1 : ℕ))) := by
    intro s hs
    have : stepIndex h s = i := by
      rw [stepIndex, Nat.floor_eq_iff (div_nonneg ((by positivity : 0 ≤ h * i).trans hs.1.le) hh.le),
        le_div_iff₀ hh, div_lt_iff₀ hh]
      have h1 := hs.1; have h2 := hs.2
      push_cast at h2
      constructor <;> linarith
    simp only [this]
  have hle (i : ℕ) : h * i ≤ h * (i + 1 : ℕ) := by push_cast; linarith
  have hi (i : ℕ) : IntervalIntegrable (fun s ↦ a (stepIndex h s)) volume (h * i) (h * (i + 1 : ℕ)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hle i)]
    exact (integrableOn_const (by simp)).congr_fun (hs i) measurableSet_Ioo
  have h1 (i : ℕ) : ∫ s in (h * i)..(h * (i + 1 : ℕ)), a (stepIndex h s) = h * a i := by
    rw [intervalIntegral.integral_of_le (hle i), integral_Ioc_eq_integral_Ioo,
      ← setIntegral_congr_fun measurableSet_Ioo (hs i)]
    simp
    left; ring_nf; exact max_eq_left hh.le
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := fun i : ℕ ↦ h * i)
    fun i _ ↦ hi i
  have h3 := IntervalIntegrable.trans_iterate (n := n) (a := fun i : ℕ ↦ h * i) fun i _ ↦ hi i
  simp only [Nat.cast_zero, mul_zero, h1] at h2 h3
  exact ⟨h3, by rw [← h2, Finset.mul_sum]⟩

/-- Sums over the time steps tend to the integral. -/
theorem tendsto_step_sum {h : ℕ → ℝ} (hh : ∀ k, 0 < h k) (h0 : Tendsto h atTop (𝓝 0))
    {a : ℕ → ℕ → ℝ} {F : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (hC : ∀ k (i : ℕ), h k * i ≤ t → |a k i| ≤ C)
    (hF : ∀ᵐ s, s ∈ Ioc 0 t → Tendsto (fun k ↦ a k (stepIndex (h k) s)) atTop (𝓝 (F s))) :
    Tendsto (fun k ↦ h k * ∑ i ∈ Finset.range (stepIndex (h k) t), a k i) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, F s)) := by
  have hbd (k) {s : ℝ} (hs : s ∈ Ioc 0 t) : |a k (stepIndex (h k) s)| ≤ C :=
    hC k _ ((mul_stepIndex_le (hh k) hs.1.le).trans hs.2)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0 (by simpa using ht))
  have h1 : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, a k (stepIndex (h k) s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, F s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (.of_forall fun k ↦ (measurable_step _ _).aestronglyMeasurable) (.of_forall fun k ↦ ?_)
      intervalIntegrable_const ?_
    · refine .of_forall fun s hs ↦ ?_
      rw [uIoc_of_le ht] at hs
      exact hbd k hs
    · rw [uIoc_of_le ht]; exact hF
  have hint (k) : IntervalIntegrable (fun s ↦ a k (stepIndex (h k) s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine Measure.integrableOn_of_bounded (M := C) (by simp)
      (measurable_step _ _).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ hbd k hs)
  have h2 : Tendsto (fun k ↦ ∫ s in (h k * stepIndex (h k) t)..t, a k (stepIndex (h k) s)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ C * h k) (fun k ↦ ?_) (by simpa using h0.const_mul C)
    have h3 := mul_stepIndex_le (hh k) ht
    have h4 := lt_mul_stepIndex (t := t) (hh k)
    have h5 : 0 ≤ h k * stepIndex (h k) t := mul_nonneg (hh k).le (Nat.cast_nonneg _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s hs ↦ ?_).trans ?_
    · rw [uIoc_of_le h3] at hs
      exact hbd k ⟨h5.trans_lt hs.1, hs.2⟩
    · rw [abs_of_nonneg (by linarith)]; gcongr; linarith
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun k ↦ ?_
  obtain ⟨h4, h5⟩ := integral_step (hh k) (a k) (stepIndex (h k) t)
  rw [← h5, ← intervalIntegral.integral_add_adjacent_intervals h4 (h4.symm.trans (hint k))]
  ring

end LeanPainleve
