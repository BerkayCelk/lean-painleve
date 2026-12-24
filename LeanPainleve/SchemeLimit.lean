import LeanPainleve.WeakMotion
import LeanPainleve.TimeStepping

/-!
# A convergent sequence of time stepping solutions

The impulses of the time stepping scheme, added up, are monotone functions of time with bounds that do not
depend on the step length. By Helly's theorem a subsequence converges as the step length tends to zero.
-/

namespace LeanPainleve

open Real Set Filter Topology MeasureTheory

/-- Density of the friction with respect to the normal force: if `S + S' = 2 μ P` for right-continuous
monotone functions, then `S - μ P` has a density `f` with `|f| ≤ μ` with respect to the measure of `P`. It is
`-μ` where `S` is locally constant, and `μ` where `S'` is locally constant. -/
theorem exists_density {μ : ℝ} (hμ : 0 ≤ μ) {P S S' : StieltjesFunction ℝ}
    (h : ∀ t, S t + S' t = 2 * μ * P t) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ᵐ t ∂P.measure, |f t| ≤ μ) ∧
      (∀ a b, a ≤ b → ∫ t in Ioc a b, f t ∂P.measure = (S b - S a) - μ * (P b - P a)) ∧
      (∀ A : Set ℝ, (∀ t ∈ A, ∃ a < t, ∃ b > t, S b = S a) → ∀ᵐ t ∂P.measure, t ∈ A → f t = -μ) ∧
      ∀ A : Set ℝ, (∀ t ∈ A, ∃ a < t, ∃ b > t, S' b = S' a) → ∀ᵐ t ∂P.measure, t ∈ A → f t = μ := by
  have hsum : S.measure + S'.measure = ENNReal.ofReal (2 * μ) • P.measure := by
    have : IsLocallyFiniteMeasure (S.measure + S'.measure) := by
      rw [← StieltjesFunction.measure_add]; infer_instance
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    rw [add_apply, smul_apply, StieltjesFunction.measure_Ioc,
      StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sub_nonneg.2 (S.mono hab.le))
        (sub_nonneg.2 (S'.mono hab.le))]
    congr 1
    linarith [h a, h b]
  have hac : S.measure + S'.measure ≪ P.measure := by
    rw [hsum]; exact Measure.smul_absolutelyContinuous
  have hS : S.measure ≪ P.measure := (Measure.le_add_right le_rfl).absolutelyContinuous.trans hac
  have hS' : S'.measure ≪ P.measure := (Measure.le_add_left le_rfl).absolutelyContinuous.trans hac
  have hrn : ∀ᵐ t ∂P.measure, S.measure.rnDeriv P.measure t + S'.measure.rnDeriv P.measure t =
      ENNReal.ofReal (2 * μ) := by
    have h1 := Measure.rnDeriv_add' S.measure S'.measure P.measure
    rw [hsum] at h1
    have h2 := Measure.rnDeriv_smul_left_of_ne_top' P.measure P.measure
      (ENNReal.ofReal_ne_top (r := 2 * μ))
    filter_upwards [h1, h2, Measure.rnDeriv_self P.measure] with t h3 h4 h5
    rw [h3] at h4
    simp only [Pi.add_apply, Pi.smul_apply, h5, smul_eq_mul, mul_one] at h4
    exact h4
  -- a set that is null for one of the two measures
  have hnull {R : StieltjesFunction ℝ} {A : Set ℝ} (hA : ∀ t ∈ A, ∃ a < t, ∃ b > t, R b = R a) :
      ∀ᵐ t ∂P.measure, t ∈ A → R.measure.rnDeriv P.measure t = 0 := by
    have h1 : R.measure A = 0 := by
      refine measure_null_of_locally_null A fun t ht ↦ ?_
      obtain ⟨a, ha, b, hb, hab⟩ := hA t ht
      refine ⟨Ioc a b, mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds ha hb), ?_⟩
      rw [StieltjesFunction.measure_Ioc, hab, sub_self, ENNReal.ofReal_zero]
    have h2 : ∫⁻ t in toMeasurable R.measure A, R.measure.rnDeriv P.measure t ∂P.measure = 0 := by
      refine le_antisymm ((Measure.setLIntegral_rnDeriv_le _).trans ?_) zero_le
      rw [measure_toMeasurable, h1]
    rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _),
      Filter.EventuallyEq, ae_restrict_iff' (measurableSet_toMeasurable _ _)] at h2
    filter_upwards [h2] with t ht htA using ht (subset_toMeasurable _ _ htA)
  have hfin : ∀ᵐ t ∂P.measure, (S.measure.rnDeriv P.measure t).toReal +
      (S'.measure.rnDeriv P.measure t).toReal = 2 * μ := by
    filter_upwards [hrn, Measure.rnDeriv_ne_top S.measure P.measure,
      Measure.rnDeriv_ne_top S'.measure P.measure] with t h1 h2 h3
    rw [← ENNReal.toReal_add h2 h3, h1, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨fun t ↦ (S.measure.rnDeriv P.measure t).toReal - μ,
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub_const μ, ?_, fun a b hab ↦ ?_,
    fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · filter_upwards [hfin] with t ht
    have h1 := ENNReal.toReal_nonneg (a := S.measure.rnDeriv P.measure t)
    have h2 := ENNReal.toReal_nonneg (a := S'.measure.rnDeriv P.measure t)
    rw [abs_le]; constructor <;> linarith
  · have hfinS : S.measure (Ioc a b) ≠ ⊤ := by
      rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
    have hfinP : P.measure (Ioc a b) ≠ ⊤ := by
      rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
    rw [integral_sub (Measure.integrableOn_toReal_rnDeriv hfinS) (integrableOn_const hfinP),
      Measure.setIntegral_toReal_rnDeriv hS, setIntegral_const, measureReal_def, measureReal_def,
      StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 (S.mono hab)),
      ENNReal.toReal_ofReal (sub_nonneg.2 (P.mono hab)), smul_eq_mul]
    ring
  · filter_upwards [hnull hA] with t ht htA
    rw [ht htA]; simp
  · filter_upwards [hnull hA, hfin] with t ht h1 htA
    rw [ht htA] at h1
    simp only [ENNReal.toReal_zero, add_zero] at h1
    linarith

/-- Time stepping solutions with step lengths `H k → 0`, and the limits of the sums of their impulses at the
times in `D`: `P` for the normal impulse `N`, `S` for `μ N + F`, `S'` for `μ N - F`. -/
structure SchemeLimit (m r l g μ Y₀ θ₀ U₀ V₀ ω₀ : ℝ) (H : ℕ → ℝ)
    (Yk θk Uk Vk ωk Nk Fk : ℕ → ℕ → ℝ) (P S S' : StieltjesFunction ℝ) (ω : ℝ → ℝ) (D : Set ℝ) :
    Prop where
  pos : ∀ k, 0 < H k
  tendsto_zero : Tendsto H atTop (𝓝 0)
  steps : ∀ k, Steps m r l g μ (H k) (Yk k) (θk k) (Uk k) (Vk k) (ωk k) (Nk k) (Fk k)
  initial : ∀ k, Yk k 0 = Y₀ ∧ θk k 0 = θ₀ ∧ Uk k 0 = U₀ ∧ Vk k 0 = V₀ ∧ ωk k 0 = ω₀
  bound : ∀ T ≥ 0, ∃ B ≥ 0, ∀ k (i : ℕ), H k * i ≤ T → |Vk k i| ≤ B ∧ |ωk k i| ≤ B ∧
    ∑ j ∈ Finset.range i, Nk k j ≤ B
  right : ∀ t, ∃ᶠ s in 𝓝[>] t, s ∈ D
  left : ∀ t, ∃ᶠ s in 𝓝[<] t, s ∈ D
  ae : ∀ᵐ t, t ∈ D
  tendsto_P : ∀ t ∈ D,
    Tendsto (fun k ↦ ∑ j ∈ Finset.range (stepIndex (H k) t), Nk k j) atTop (𝓝 (P t))
  tendsto_S : ∀ t ∈ D, Tendsto (fun k ↦ ∑ j ∈ Finset.range (stepIndex (H k) t),
    (μ * Nk k j + Fk k j)) atTop (𝓝 (S t))
  tendsto_S' : ∀ t ∈ D, Tendsto (fun k ↦ ∑ j ∈ Finset.range (stepIndex (H k) t),
    (μ * Nk k j - Fk k j)) atTop (𝓝 (S' t))
  tendsto_ω : ∀ t ∈ D, Tendsto (fun k ↦ ωk k (stepIndex (H k) t)) atTop (𝓝 (ω t))
  sum_eq : ∀ t, S t + S' t = 2 * μ * P t
  neg : ∀ t < 0, P t = 0 ∧ S t = 0 ∧ ω t = ω₀
  right_ω : ∀ t, ContinuousWithinAt ω (Ici t) t
  integrable_ω : ∀ a b, IntervalIntegrable ω volume a b

theorem frequently_right {D : Set ℝ} (hD : Dᶜ.Countable) (t : ℝ) : ∃ᶠ s in 𝓝[>] t, s ∈ D := by
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro U hU
  obtain ⟨a, b, hab, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
  obtain ⟨s, h1, h2⟩ := (hD.dense_compl ℝ).exists_between hab.2
  exact ⟨s, h ⟨hab.1.trans h2.1, h2.2⟩, by simpa using h1, h2.1⟩

theorem frequently_left {D : Set ℝ} (hD : Dᶜ.Countable) (t : ℝ) : ∃ᶠ s in 𝓝[<] t, s ∈ D := by
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro U hU
  obtain ⟨a, b, hab, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
  obtain ⟨s, h1, h2⟩ := (hD.dense_compl ℝ).exists_between hab.1
  exact ⟨s, h ⟨h2.1, h2.2.trans hab.2⟩, by simpa using h1, h2.2⟩

/-- Right-continuous functions that agree on `D` are equal. -/
theorem eq_of_eq_on {D : Set ℝ} (hD : ∀ t, ∃ᶠ s in 𝓝[>] t, s ∈ D) {f f' : ℝ → ℝ}
    (hf : ∀ t, ContinuousWithinAt f (Ici t) t) (hf' : ∀ t, ContinuousWithinAt f' (Ici t) t)
    (h : ∀ t ∈ D, f t = f' t) (t : ℝ) : f t = f' t :=
  tendsto_nhds_unique_of_frequently_eq ((hf t).mono_left (nhdsWithin_mono t Ioi_subset_Ici_self))
    ((hf' t).mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)) ((hD t).mono h)

variable {m r l g μ : ℝ}

/-- For every initial state there is a convergent sequence of time stepping solutions. -/
theorem exists_schemeLimit (hm : 0 < m) (hr : 0 < r) (hg : 0 ≤ g) (hl : 0 ≤ l) (hμ : 0 ≤ μ)
    (Y₀ θ₀ U₀ V₀ ω₀ : ℝ) : ∃ H Yk θk Uk Vk ωk Nk Fk P S S' ω D,
      SchemeLimit m r l g μ Y₀ θ₀ U₀ V₀ ω₀ H Yk θk Uk Vk ωk Nk Fk P S S' ω D := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, h = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hpos (k) : 0 < h k := by rw [hh]; positivity
  have hzero : Tendsto h atTop (𝓝 0) := by rw [hh]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  choose Yk θk Uk Vk ωk Nk Fk hst h1 h2 h3 h4 h5 using fun k ↦
    exists_steps hm hr hμ l g (h k) Y₀ θ₀ U₀ V₀ ω₀
  -- bounds
  obtain ⟨R, hR⟩ : ∃ R, R = √(U₀ ^ 2 + V₀ ^ 2 + (r * ω₀) ^ 2) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hR2 : U₀ ^ 2 + V₀ ^ 2 + (r * ω₀) ^ 2 = R ^ 2 := by rw [hR, sq_sqrt (by positivity)]
  have hbound : ∀ T ≥ 0, ∃ B ≥ 0, ∀ k (i : ℕ), h k * i ≤ T → |Vk k i| ≤ B ∧ |ωk k i| ≤ B ∧
      ∑ j ∈ Finset.range i, Nk k j ≤ B := by
    intro T hT
    obtain ⟨A, hA⟩ : ∃ A, A = R + g * T := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    refine ⟨A + A / r + (2 * m * A + m * g * T), by positivity, fun k i hi ↦ ?_⟩
    have e := (hst k).velocity_bound hm hg (hpos k).le hR0 (by rw [h3, h4, h5, hR2]) i
    have e0 : 0 ≤ h k * i := mul_nonneg (hpos k).le (Nat.cast_nonneg i)
    have e1 : (R + g * (h k * i)) ^ 2 ≤ A ^ 2 := by rw [hA]; gcongr
    have hV : |Vk k i| ≤ A := by
      refine abs_le_of_sq_le_sq (?_) hA0
      linarith [sq_nonneg (Uk k i), sq_nonneg (r * ωk k i)]
    have hω : |ωk k i| ≤ A / r := by
      rw [le_div_iff₀ hr]
      have : |r * ωk k i| ≤ A := abs_le_of_sq_le_sq
        (by linarith [sq_nonneg (Uk k i), sq_nonneg (Vk k i)]) hA0
      rwa [abs_mul, abs_of_pos hr, mul_comm] at this
    have hV0 : |V₀| ≤ A := by
      refine abs_le_of_sq_le_sq ?_ hA0
      have : R ^ 2 ≤ A ^ 2 := by rw [hA]; gcongr; linarith [mul_nonneg hg hT]
      linarith [sq_nonneg U₀, sq_nonneg (r * ω₀)]
    have q1 : 0 ≤ A / r := by positivity
    have q2 : 0 ≤ 2 * m * A + m * g * T := by positivity
    refine ⟨by linarith, by linarith, ?_⟩
    have e2 := (hst k).sum_vertical i
    rw [h4] at e2
    have e3 : m * (Vk k i - V₀) ≤ m * (2 * A) := by
      gcongr; linarith [(abs_le.1 hV).2, (abs_le.1 hV0).1]
    have e4 : m * g * (h k * i) ≤ m * g * T := by gcongr
    linarith
  -- four monotone sequences
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin 4 → ℕ → ℝ, c = fun k ↦
    ![fun n ↦ ∑ j ∈ Finset.range n, Nk k j, fun n ↦ ∑ j ∈ Finset.range n, (μ * Nk k j + Fk k j),
      fun n ↦ ∑ j ∈ Finset.range n, (μ * Nk k j - Fk k j),
      fun n ↦ l * (1 + μ) * ∑ j ∈ Finset.range n, Nk k j + m * r ^ 2 * ωk k n] := ⟨_, rfl⟩
  have c0 (k n) : c k 0 n = ∑ j ∈ Finset.range n, Nk k j := by rw [hc]; rfl
  have c1 (k n) : c k 1 n = ∑ j ∈ Finset.range n, (μ * Nk k j + Fk k j) := by rw [hc]; rfl
  have c2 (k n) : c k 2 n = ∑ j ∈ Finset.range n, (μ * Nk k j - Fk k j) := by rw [hc]; rfl
  have c3 (k n) : c k 3 n = l * (1 + μ) * ∑ j ∈ Finset.range n, Nk k j + m * r ^ 2 * ωk k n := by
    rw [hc]; rfl
  have cmono (k i) : Monotone (c k i) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have q1 := (hst k).nonneg n
    have q2 := abs_le.1 ((hst k).cone n)
    fin_cases i
    · change c k 0 n ≤ c k 0 (n + 1)
      rw [c0, c0, Finset.sum_range_succ]; linarith
    · change c k 1 n ≤ c k 1 (n + 1)
      rw [c1, c1, Finset.sum_range_succ]; linarith
    · change c k 2 n ≤ c k 2 (n + 1)
      rw [c2, c2, Finset.sum_range_succ]; linarith
    · change c k 3 n ≤ c k 3 (n + 1)
      rw [c3, c3, Finset.sum_range_succ]
      have q3 := (hst k).moment n
      have q4 : |Fk k n * sin (θk k (n + 1))| ≤ μ * Nk k n * 1 := by
        rw [abs_mul]
        exact mul_le_mul ((hst k).cone n) (abs_sin_le_one _) (abs_nonneg _) ((abs_nonneg _).trans ((hst k).cone n))
      have q5 : Nk k n * cos (θk k (n + 1)) ≤ Nk k n * 1 := by gcongr; exact cos_le_one _
      have q6 : 0 ≤ l * (μ * Nk k n + Nk k n + (Fk k n * sin (θk k (n + 1)) -
          Nk k n * cos (θk k (n + 1)))) := mul_nonneg hl (by linarith [(abs_le.1 q4).1])
      linarith
  have hidx (k) {t : ℝ} : h k * stepIndex (h k) t ≤ max t 0 := by
    rcases le_total 0 t with ht | ht
    · exact (mul_stepIndex_le (hpos k) ht).trans (le_max_left _ _)
    · rw [stepIndex_neg (hpos k) ht]; simp
  have cbound (i) (t : ℝ) : ∃ C, ∀ k, |c k i (stepIndex (h k) t)| ≤ C := by
    obtain ⟨B, hB, hb⟩ := hbound (max t 0) (le_max_right _ _)
    refine ⟨(2 * μ + 1) * B + (l * (1 + μ) * B + m * r ^ 2 * B), fun k ↦ ?_⟩
    obtain ⟨-, b2, b3⟩ := hb k _ (hidx k)
    obtain ⟨n, hn⟩ : ∃ n, n = stepIndex (h k) t := ⟨_, rfl⟩
    rw [← hn] at b2 b3 ⊢
    have p0 : 0 ≤ ∑ j ∈ Finset.range n, Nk k j := Finset.sum_nonneg fun j _ ↦ (hst k).nonneg j
    have p1 : ∑ j ∈ Finset.range n, (μ * Nk k j + Fk k j) + ∑ j ∈ Finset.range n,
        (μ * Nk k j - Fk k j) = 2 * μ * ∑ j ∈ Finset.range n, Nk k j := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have p2 : 0 ≤ ∑ j ∈ Finset.range n, (μ * Nk k j + Fk k j) := Finset.sum_nonneg fun j _ ↦ by
      linarith [(abs_le.1 ((hst k).cone j)).1]
    have p3 : 0 ≤ ∑ j ∈ Finset.range n, (μ * Nk k j - Fk k j) := Finset.sum_nonneg fun j _ ↦ by
      linarith [(abs_le.1 ((hst k).cone j)).2]
    have p4 : 2 * μ * ∑ j ∈ Finset.range n, Nk k j ≤ 2 * μ * B := by gcongr
    have p5 : 0 ≤ l * (1 + μ) * B + m * r ^ 2 * B := by positivity
    have p6 : 0 ≤ 2 * μ * B := by positivity
    fin_cases i
    · change |c k 0 n| ≤ _
      rw [c0, abs_of_nonneg p0]; linarith
    · change |c k 1 n| ≤ _
      rw [c1, abs_of_nonneg p2]; linarith
    · change |c k 2 n| ≤ _
      rw [c2, abs_of_nonneg p3]; linarith
    · change |c k 3 n| ≤ _
      rw [c3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (m * r ^ 2), abs_of_nonneg (by positivity : 0 ≤ m * r ^ 2), abs_of_nonneg (by positivity)]
      have p7 : l * (1 + μ) * ∑ j ∈ Finset.range n, Nk k j ≤ l * (1 + μ) * B := by gcongr
      have p8 : m * r ^ 2 * |ωk k n| ≤ m * r ^ 2 * B := by gcongr
      linarith
  obtain ⟨φ, hφ, G, hG, hGr, hGt⟩ := exists_monotone_limit
    (F := fun k i t ↦ c k i (stepIndex (h k) t))
    (fun k i ↦ (cmono k i).comp (stepIndex_mono (hpos k))) cbound
  obtain ⟨D, hD⟩ : ∃ D : Set ℝ, D = {t | ∀ i, ContinuousAt (G i) t} := ⟨_, rfl⟩
  have hDc : Dᶜ.Countable := by
    have : Dᶜ = ⋃ i, {t | ¬ ContinuousAt (G i) t} := by rw [hD]; ext t; simp
    rw [this]
    exact countable_iUnion fun i ↦ (hG i).countable_not_continuousAt
  have hr2 := frequently_right hDc
  have hGt' (i) {t} (ht : t ∈ D) : Tendsto (fun k ↦ c (φ k) i (stepIndex (h (φ k)) t)) atTop
      (𝓝 (G i t)) := hGt i t (by rw [hD] at ht; exact ht i)
  have hGneg (i) (a : ℝ) (ha : ∀ k, c k i 0 = a) (t : ℝ) (ht : t < 0) : G i t = a := by
    have h1 {s : ℝ} (hs : s ∈ D) (h0 : s < 0) : G i s = a := by
      refine tendsto_nhds_unique (hGt' i hs) (tendsto_const_nhds.congr fun k ↦ ?_)
      rw [stepIndex_neg (hpos _) h0.le, ha]
    obtain ⟨s, hs1, hs2⟩ := (hr2 t).and_eventually (Ioo_mem_nhdsGT ht) |>.exists
    obtain ⟨s', hs1', hs2'⟩ := (hr2 (t - 1)).and_eventually
      (Ioo_mem_nhdsGT (show t - 1 < t by linarith)) |>.exists
    exact le_antisymm ((hG i hs2.1.le).trans (h1 hs1 hs2.2).le)
      ((h1 hs1' (hs2'.2.trans ht)).ge.trans (hG i hs2'.2.le))
  have hmr : m * r ^ 2 ≠ 0 := by positivity
  let P : StieltjesFunction ℝ := ⟨G 0, hG 0, hGr 0⟩
  let S : StieltjesFunction ℝ := ⟨G 1, hG 1, hGr 1⟩
  let S' : StieltjesFunction ℝ := ⟨G 2, hG 2, hGr 2⟩
  refine ⟨fun k ↦ h (φ k), fun k ↦ Yk (φ k), fun k ↦ θk (φ k), fun k ↦ Uk (φ k), fun k ↦ Vk (φ k),
    fun k ↦ ωk (φ k), fun k ↦ Nk (φ k), fun k ↦ Fk (φ k), P, S, S',
    fun t ↦ (G 3 t - l * (1 + μ) * G 0 t) / (m * r ^ 2), D, ?_⟩
  refine ⟨fun k ↦ hpos _, hzero.comp hφ.tendsto_atTop, fun k ↦ hst _,
    fun k ↦ ⟨h1 _, h2 _, h3 _, h4 _, h5 _⟩, fun T hT ↦ ?_, hr2, frequently_left hDc,
    hDc.ae_notMem volume |>.mono fun t ht ↦ by simpa using ht, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, fun t ht ↦ ⟨?_, ?_, ?_⟩, fun t ↦ ?_, fun a b ↦ ?_⟩
  · obtain ⟨B, hB, hb⟩ := hbound T hT
    exact ⟨B, hB, fun k i hi ↦ hb _ i hi⟩
  · exact (hGt' 0 ht).congr fun k ↦ c0 _ _
  · exact (hGt' 1 ht).congr fun k ↦ c1 _ _
  · exact (hGt' 2 ht).congr fun k ↦ c2 _ _
  · refine (((hGt' 3 ht).sub ((hGt' 0 ht).const_mul (l * (1 + μ)))).div_const (m * r ^ 2)).congr
      fun k ↦ ?_
    rw [c3, c0]; field_simp; ring
  · refine eq_of_eq_on hr2 (fun t ↦ (hGr 1 t).add (hGr 2 t)) (fun t ↦ (hGr 0 t).const_mul (2 * μ))
      fun t ht ↦ ?_
    refine tendsto_nhds_unique ((hGt' 1 ht).add (hGt' 2 ht))
      (((hGt' 0 ht).const_mul (2 * μ)).congr fun k ↦ ?_)
    rw [c0, c1, c2, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · exact hGneg 0 0 (fun k ↦ by rw [c0]; simp) t ht
  · exact hGneg 1 0 (fun k ↦ by rw [c1]; simp) t ht
  · rw [hGneg 0 0 (fun k ↦ by rw [c0]; simp) t ht,
      hGneg 3 (m * r ^ 2 * ω₀) (fun k ↦ by rw [c3, h5]; simp) t ht]
    field_simp
    ring
  · exact ((hGr 3 t).sub ((hGr 0 t).const_mul _)).div_const _
  · exact (((hG 3).intervalIntegrable).sub ((hG 0).intervalIntegrable.const_mul _)).div_const _

end LeanPainleve
