import LeanPainleve.GlobalMotion
import LeanPainleve.ContactMotion

/-!
# Properties of motions with impacts

* `WeakMotion.impact`: where the normal force has a point mass, the velocities jump, and the jump satisfies the
  laws of an inelastic impact with Coulomb friction.
* `WeakMotion.impulse_of_paradox`: at a state of the paradox without solution an impulse is forced, although
  the contact point does not approach the floor.
-/

namespace LeanPainleve

open Real Set Filter Topology MeasureTheory

namespace WeakMotion

variable {m r l g μ Y₀ θ₀ U₀ V₀ ω₀ : ℝ} {Y θ U V ω f : ℝ → ℝ} {Λ : Measure ℝ}
  (W : WeakMotion m r l g μ Y₀ θ₀ U₀ V₀ ω₀ Y θ U V ω f Λ)

include W

theorem measure_Icc_ne_top (a b : ℝ) : Λ (Icc a b) ≠ ⊤ :=
  have := W.locallyFinite
  (isCompact_Icc.measure_lt_top).ne

theorem integrableOn (a b : ℝ) : IntegrableOn f (Icc a b) Λ :=
  Measure.integrableOn_of_bounded (M := μ) (W.measure_Icc_ne_top a b) W.measurable.aestronglyMeasurable
    (ae_restrict_of_ae W.cone)

theorem continuousOn_angle (T : ℝ) (hT : 0 ≤ T) : ContinuousOn θ (Icc 0 T) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval' (W.integrable_ω T hT) left_mem_uIcc
  rw [uIcc_of_le hT] at h1
  exact (h1.const_add θ₀).congr fun t ht ↦ W.angle t ht.1

theorem integrableOn_moment (hl : 0 ≤ l) (hμ : 0 ≤ μ) (T : ℝ) (hT : 0 ≤ T) :
    IntegrableOn (fun s ↦ l * (f s * sin (θ s) - cos (θ s))) (Icc 0 T) Λ := by
  have hθ := W.continuousOn_angle T hT
  have : IsFiniteMeasure (Λ.restrict (Icc 0 T)) :=
    isFiniteMeasure_restrict.2 (W.measure_Icc_ne_top 0 T)
  refine Integrable.of_bound ?_ (l * (μ + 1)) (ae_restrict_of_ae ?_)
  · refine AEStronglyMeasurable.const_mul ?_ l
    exact (W.measurable.aestronglyMeasurable.mul ((continuous_sin.comp_continuousOn
      hθ).aestronglyMeasurable measurableSet_Icc)).sub ((continuous_cos.comp_continuousOn
        hθ).aestronglyMeasurable measurableSet_Icc)
  · filter_upwards [W.cone] with s hs
    rw [norm_eq_abs, abs_mul, abs_of_nonneg hl]
    gcongr
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_cos_le_one _))
    rw [abs_mul]
    calc |f s| * |sin (θ s)| ≤ μ * 1 := mul_le_mul hs (abs_sin_le_one _) (abs_nonneg _) hμ
      _ = μ := mul_one μ

/-- **The law of impact.** At a point mass of the normal force the contact point is on the floor and does not leave
it, and the friction is given by Coulomb's law for the velocity after the impact. -/
theorem impact {t : ℝ} (ht : Λ {t} ≠ 0) : Y t = l * sin (θ t) ∧ V t = l * cos (θ t) * ω t ∧
    |f t| ≤ μ ∧ (0 < U t + l * sin (θ t) * ω t → f t = -μ) ∧
      (U t + l * sin (θ t) * ω t < 0 → f t = μ) := by
  have key {p : ℝ → Prop} (h : ∀ᵐ s ∂Λ, p s) : p t := by
    by_contra h0
    exact ht (measure_mono_null (singleton_subset_iff.2 h0) (ae_iff.1 h))
  exact ⟨(key W.contact).1, (key W.contact).2, key W.cone, key W.slides_right, key W.slides_left⟩

/-- The impulses directly after the time `t` tend to zero. -/
theorem tendsto_Ioc (t : ℝ) : Tendsto (fun s ↦ Λ.real (Ioc t s)) (𝓝[≥] t) (𝓝 0) := by
  have hfin (s : ℝ) : Λ (Ioc t s) ≠ ⊤ :=
    ne_top_of_le_ne_top (W.measure_Icc_ne_top t s) (measure_mono Ioc_subset_Icc_self)
  have h1 : Tendsto (fun s ↦ Λ (Ioc t s)) (𝓝[>] t) (𝓝 (Λ (⋂ s > t, Ioc t s))) :=
    tendsto_measure_biInter_gt (fun s _ ↦ measurableSet_Ioc.nullMeasurableSet)
      (fun s s' _ hs ↦ Ioc_subset_Ioc_right hs) ⟨t + 1, by linarith, hfin _⟩
  have h2 : (⋂ s > t, Ioc t s) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    simp only [mem_iInter, mem_Ioc] at hx
    have h3 := (hx (t + 1) (by linarith)).1
    have h4 := (hx ((t + x) / 2) (by linarith)).2
    linarith
  rw [h2, measure_empty] at h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have h4 : ContinuousWithinAt (fun s ↦ Λ.real (Ioc t s)) (Ioi t) t := by
    rw [ENNReal.toReal_zero] at h3
    rw [ContinuousWithinAt, Ioc_self, measureReal_empty]
    exact h3
  have h5 := continuousWithinAt_Ioi_iff_Ici.1 h4
  rw [ContinuousWithinAt] at h5
  simpa using h5

theorem right_V (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) : ContinuousWithinAt V (Ici t) t := by
  have h1 : Tendsto (fun s ↦ V t + Λ.real (Ioc t s) / m - g * (s - t)) (𝓝[≥] t) (𝓝 (V t)) := by
    have h2 : Tendsto (fun s : ℝ ↦ g * (s - t)) (𝓝[≥] t) (𝓝 (g * (t - t))) :=
      ((continuous_id.sub continuous_const).const_mul g).continuousWithinAt
    have h3 := (((W.tendsto_Ioc t).div_const m).const_add (V t)).sub h2
    simpa using h3
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : t ≤ s := hs
  have e1 := W.vertical t ht
  have e2 := W.vertical s (ht.trans hs)
  have e3 : Λ.real (Icc 0 s) = Λ.real (Icc 0 t) + Λ.real (Ioc t s) := by
    rw [← Icc_union_Ioc_eq_Icc ht hs, measureReal_union (by
      rw [Set.disjoint_left]; intro x h1 h2; exact absurd h1.2 h2.1.not_ge) measurableSet_Ioc
        (W.measure_Icc_ne_top 0 t) (ne_top_of_le_ne_top (W.measure_Icc_ne_top t s)
          (measure_mono Ioc_subset_Icc_self))]
  rw [e3] at e2
  field_simp
  linarith

theorem right_ω (hm : 0 < m) (hr : 0 < r) (hl : 0 ≤ l) (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt ω (Ici t) t := by
  have h1 : Tendsto (fun s ↦ l * (μ + 1) * Λ.real (Ioc t s) / (m * r ^ 2)) (𝓝[≥] t) (𝓝 0) := by
    simpa using ((W.tendsto_Ioc t).const_mul (l * (μ + 1))).div_const (m * r ^ 2)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun s ↦ norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : t ≤ s := hs
  have e1 := W.moment t ht
  have e2 := W.moment s (ht.trans hs)
  have hi := W.integrableOn_moment hl hμ s (ht.trans hs)
  have e3 := setIntegral_union (μ := Λ) (f := fun s ↦ l * (f s * sin (θ s) - cos (θ s)))
    (s := Icc 0 t) (t := Ioc t s) (by
      rw [Set.disjoint_left]; intro x h1 h2; exact absurd h1.2 h2.1.not_ge) measurableSet_Ioc
    (hi.mono_set (Icc_subset_Icc_right hs)) (hi.mono_set fun x hx ↦ ⟨ht.trans hx.1.le, hx.2⟩)
  rw [Icc_union_Ioc_eq_Icc ht hs] at e3
  have e4 : m * r ^ 2 * (ω s - ω t) = ∫ x in Ioc t s, l * (f x * sin (θ x) - cos (θ x)) ∂Λ := by
    linarith
  have e5 : |∫ x in Ioc t s, l * (f x * sin (θ x) - cos (θ x)) ∂Λ| ≤ l * (μ + 1) * Λ.real (Ioc t s) := by
    rw [← norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae' (lt_top_iff_ne_top.2 (ne_top_of_le_ne_top
      (W.measure_Icc_ne_top t s) (measure_mono Ioc_subset_Icc_self))) ?_
    filter_upwards [W.cone] with x hx _
    rw [norm_eq_abs, abs_mul, abs_of_nonneg hl]
    gcongr
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_cos_le_one _))
    rw [abs_mul]
    calc |f x| * |sin (θ x)| ≤ μ * 1 := mul_le_mul hx (abs_sin_le_one _) (abs_nonneg _) hμ
      _ = μ := mul_one μ
  rw [← e4, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m * r ^ 2)] at e5
  rw [norm_eq_abs, le_div_iff₀ (by positivity)]
  linarith

omit W in
theorem hasDerivWithinAt_integral {q : ℝ → ℝ} (a : ℝ) (hq : ∀ t ≥ 0, IntervalIntegrable q volume 0 t)
    {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousWithinAt q (Ici t) t) :
    HasDerivWithinAt (fun t ↦ a + ∫ s in (0 : ℝ)..t, q s) (q t) (Ici t) t := by
  have hm : StronglyMeasurableAtFilter q (𝓝[Ioi t] t) := by
    refine ⟨Ioc t (t + 1), Ioc_mem_nhdsGT (by linarith), ?_⟩
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
      ((hq t ht).symm.trans (hq (t + 1) (by linarith)))).aestronglyMeasurable
  exact (intervalIntegral.integral_hasDerivWithinAt_right (hq t ht) (s := Ici t) (t := Ioi t) hm
    (hc.mono Ioi_subset_Ici_self)).const_add a

theorem hasDerivWithinAt_height (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt Y (V t) (Ici t) t :=
  (hasDerivWithinAt_integral Y₀ W.integrable_V ht (W.right_V hm ht)).congr
    (fun s hs ↦ W.height s (ht.trans hs)) (W.height t ht)

theorem hasDerivWithinAt_angle (hm : 0 < m) (hr : 0 < r) (hl : 0 ≤ l) (hμ : 0 ≤ μ) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt θ (ω t) (Ici t) t :=
  (hasDerivWithinAt_integral θ₀ W.integrable_ω ht (W.right_ω hm hr hl hμ ht)).congr
    (fun s hs ↦ W.angle s (ht.trans hs)) (W.angle t ht)

theorem angle_zero : θ 0 = θ₀ := by simpa using W.angle 0 le_rfl

theorem height_zero : Y 0 = Y₀ := by simpa using W.height 0 le_rfl

/-- The velocities after the impulse at the time `0`. -/
theorem jump_zero : m * (U 0 - U₀) = Λ.real {0} * f 0 ∧ m * (V 0 - V₀) = Λ.real {0} ∧
    m * r ^ 2 * (ω 0 - ω₀) = Λ.real {0} * (l * (f 0 * sin θ₀ - cos θ₀)) := by
  have h1 := W.horizontal 0 le_rfl
  have h2 := W.vertical 0 le_rfl
  have h3 := W.moment 0 le_rfl
  rw [Icc_self] at h1 h2 h3
  rw [integral_singleton, smul_eq_mul] at h1 h3
  rw [W.angle_zero] at h3
  exact ⟨h1, by simpa using h2, h3⟩

/-- **An impulse is forced in the paradox.** Let the contact point slide to the left on the floor in a state in
which no contact force satisfies the laws. Then every motion has an impulse at this moment, although
the contact point has no normal velocity, and after it the contact point does not slide to the left any
more. -/
theorem impulse_of_paradox (hm : 0 < m) (hr : 0 < r) (hl : 0 ≤ l) (hμ : 0 ≤ μ)
    (hD : 0 < press l g θ₀ ω₀) (hb : contactCoeff r l μ θ₀ < 0) (hu : U₀ + l * sin θ₀ * ω₀ < 0)
    (hv : V₀ = l * cos θ₀ * ω₀) (hy : Y₀ = l * sin θ₀) :
    0 < Λ.real {0} ∧ 0 ≤ U 0 + l * sin θ₀ * ω 0 := by
  obtain ⟨j1, j2, j3⟩ := W.jump_zero
  obtain ⟨q, hq⟩ : ∃ q, q = l ^ 2 / r ^ 2 := ⟨_, rfl⟩
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have hpos : 0 < Λ.real {0} := by
    refine measureReal_nonneg.lt_of_ne fun h0 ↦ ?_
    rw [← h0, zero_mul] at j1 j3
    rw [← h0] at j2
    have hU0 : U 0 = U₀ := by linarith [(mul_eq_zero.1 j1).resolve_left hm.ne']
    have hV0 : V 0 = V₀ := by linarith [(mul_eq_zero.1 j2).resolve_left hm.ne']
    have hω0 : ω 0 = ω₀ := by linarith [(mul_eq_zero.1 j3).resolve_left (by positivity)]
    have dθ := W.hasDerivWithinAt_angle hm hr hl hμ le_rfl
    have cθ : Tendsto θ (𝓝[≥] 0) (𝓝 θ₀) := by rw [← W.angle_zero]; exact dθ.continuousWithinAt
    have cω : Tendsto ω (𝓝[≥] 0) (𝓝 ω₀) := by rw [← hω0]; exact W.right_ω hm hr hl hμ le_rfl
    have hreal (t : ℝ) (ht : 0 ≤ t) : Λ.real (Icc 0 t) = Λ.real (Ioc 0 t) := by
      rw [← Icc_union_Ioc_eq_Icc le_rfl ht, Icc_self, measureReal_union (by simp) measurableSet_Ioc
        (by simpa using W.measure_Icc_ne_top 0 0) (ne_top_of_le_ne_top (W.measure_Icc_ne_top 0 t)
          (measure_mono Ioc_subset_Icc_self)), ← h0, zero_add]
    -- the contact point keeps sliding to the left for a short time
    have cU : Tendsto U (𝓝[≥] 0) (𝓝 U₀) := by
      have h1 : Tendsto (fun t ↦ μ * Λ.real (Ioc 0 t) / m) (𝓝[≥] 0) (𝓝 0) := by
        simpa using ((W.tendsto_Ioc 0).const_mul μ).div_const m
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (.of_forall fun s ↦ norm_nonneg _) ?_ h1
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 ≤ t := ht
      have h2 : |∫ s in Icc 0 t, f s ∂Λ| ≤ μ * Λ.real (Icc 0 t) := by
        rw [← norm_eq_abs]
        exact norm_setIntegral_le_of_norm_le_const_ae' (lt_top_iff_ne_top.2 (W.measure_Icc_ne_top 0 t))
          (W.cone.mono fun s hs _ ↦ hs)
      rw [← W.horizontal t ht, abs_mul, abs_of_pos hm, hreal t ht] at h2
      rw [norm_eq_abs, le_div_iff₀ hm]; linarith
    have hslide : ∀ᶠ t in 𝓝[≥] (0 : ℝ), U t + l * sin (θ t) * ω t < 0 :=
      (cU.add ((((continuous_sin.tendsto _).comp cθ).const_mul l).mul cω)).eventually_lt_const hu
    -- the response to the normal force stays negative
    have hK : ∀ᶠ x in 𝓝 θ₀ ×ˢ 𝓝 θ₀, 1 + q * cos x.1 * (cos x.2 - μ * sin x.2) < 0 := by
      rw [← nhds_prod_eq]
      have hc : Continuous fun x : ℝ × ℝ ↦ 1 + q * cos x.1 * (cos x.2 - μ * sin x.2) := by fun_prop
      refine (hc.tendsto (θ₀, θ₀)).eventually_lt_const ?_
      rw [contactCoeff, ← hq] at hb
      simpa [mul_assoc] using hb
    obtain ⟨A, hA, hAK⟩ := eventually_prod_self_iff
      (r := fun x y ↦ 1 + q * cos x * (cos y - μ * sin y) < 0) |>.1 hK
    -- without contact force the contact point accelerates downwards
    have hψ : ∀ᶠ t in 𝓝[≥] (0 : ℝ), l * (cos θ₀ - cos (θ t)) * ω₀ - g * t ≤
        -(press l g θ₀ ω₀ / 2) * t := by
      have d1 : HasDerivWithinAt (fun t ↦ l * (cos θ₀ - cos (θ t)) * ω₀ - g * t)
          (-press l g θ₀ ω₀) (Ici 0) 0 := by
        have := (((dθ.cos.const_sub (cos θ₀)).const_mul l).mul_const ω₀).fun_sub
          ((hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.const_mul g)
        refine this.congr_deriv ?_
        rw [W.angle_zero, hω0, press]; ring
      have d2 := (hasDerivWithinAt_iff_tendsto_slope.1 d1).eventually_lt_const
        (show -press l g θ₀ ω₀ < -(press l g θ₀ ω₀ / 2) by linarith)
      rw [Ici_sdiff_left] at d2
      rw [← insert_Ioi, nhdsWithin_insert, eventually_sup]
      refine ⟨by simp [W.angle_zero], ?_⟩
      filter_upwards [d2, self_mem_nhdsWithin] with t h1 h2
      have h2 : 0 < t := h2
      rw [slope_def_field, W.angle_zero, sub_self, mul_zero, zero_mul, mul_zero, sub_zero, sub_zero,
        sub_zero, div_lt_iff₀ h2] at h1
      exact h1.le
    obtain ⟨δ, hδ, hall⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (hslide.and ((cθ.eventually hA).and hψ))
    have hδ : 0 < δ := hδ
    -- so its normal velocity is negative
    have hvel (t : ℝ) (ht : t ∈ Icc 0 δ) :
        V t - l * cos (θ t) * ω t ≤ -(press l g θ₀ ω₀ / 2) * t := by
      obtain ⟨-, h2, h3⟩ := hall ht
      have hsub : Icc 0 t ⊆ Icc 0 δ := Icc_subset_Icc_right ht.2
      have e1 := W.vertical t ht.1
      have e2 := W.moment t ht.1
      have hi := W.integrableOn_moment hl hμ t ht.1
      have hone : IntegrableOn (fun _ ↦ (1 : ℝ)) (Icc 0 t) Λ :=
        integrableOn_const (W.measure_Icc_ne_top 0 t)
      have e3 : Λ.real (Icc 0 t) - l * cos (θ t) / r ^ 2 *
          ∫ s in Icc 0 t, l * (f s * sin (θ s) - cos (θ s)) ∂Λ ≤ 0 := by
        have e4 : Λ.real (Icc 0 t) = ∫ _ in Icc 0 t, (1 : ℝ) ∂Λ := by simp
        rw [e4, ← integral_const_mul, ← integral_sub hone (hi.const_mul _)]
        refine integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Icc).2 ?_)
        filter_upwards [W.slides_left] with s hs hst
        obtain ⟨g1, g2, -⟩ := hall (hsub hst)
        have := hAK _ h2 _ g2
        rw [hs g1]
        have e5 : 1 - l * cos (θ t) / r ^ 2 * (l * (μ * sin (θ s) - cos (θ s))) =
            1 + q * cos (θ t) * (cos (θ s) - μ * sin (θ s)) := by rw [hq]; field_simp; ring
        rw [e5]; exact this.le
      rw [← e2] at e3
      have e6 : l * cos (θ t) / r ^ 2 * (m * r ^ 2 * (ω t - ω₀)) = m * (l * cos (θ t) * (ω t - ω₀)) := by
        field_simp
      rw [e6] at e3
      have e7 : m * (V t - l * cos (θ t) * ω t) ≤ m * (-(press l g θ₀ ω₀ / 2) * t) := by
        have := mul_le_mul_of_nonneg_left h3 hm.le
        rw [hv] at e1
        linarith
      exact le_of_mul_le_mul_left e7 hm
    -- and it goes below the floor
    have hYc : ContinuousOn Y (Icc 0 δ) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' (W.integrable_V δ hδ.le) left_mem_uIcc
      rw [uIcc_of_le hδ.le] at h1
      exact (h1.const_add Y₀).congr fun t ht ↦ W.height t ht.1
    have hfin := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := δ)
      (f := fun t ↦ Y t - l * sin (θ t)) (f' := fun t ↦ V t - l * cos (θ t) * ω t)
      (B := fun t ↦ -(press l g θ₀ ω₀ / 4) * t ^ 2) (B' := fun t ↦ -(press l g θ₀ ω₀ / 2) * t)
      (hYc.sub ((continuous_sin.comp_continuousOn (W.continuousOn_angle δ hδ.le)).const_mul l))
      (fun t ht ↦ ((W.hasDerivWithinAt_height hm ht.1).fun_sub
        ((W.hasDerivWithinAt_angle hm hr hl hμ ht.1).sin.const_mul l)).congr_deriv (by ring))
      (by rw [W.height_zero, W.angle_zero, hy]; simp) (by fun_prop)
      (fun t _ ↦ (((hasDerivAt_pow 2 t).const_mul (-(press l g θ₀ ω₀ / 4))).hasDerivWithinAt).congr_deriv
        (by push_cast; ring)) (fun t ht ↦ hvel t ⟨ht.1, ht.2.le⟩) (right_mem_Icc.2 hδ.le)
    have h2 := W.floor δ hδ.le
    have h3 : 0 < press l g θ₀ ω₀ / 4 * δ ^ 2 := by positivity
    linarith
  refine ⟨hpos, ?_⟩
  by_contra! h1
  have h2 : Λ {0} ≠ 0 := fun h ↦ by rw [measureReal_def, h] at hpos; simp at hpos
  obtain ⟨-, i2, -, -, i5⟩ := W.impact h2
  rw [W.angle_zero] at i2 i5
  rw [i5 h1] at j3
  have e : Λ.real {0} * contactCoeff r l μ θ₀ = 0 := by
    have e1 : ω 0 - ω₀ = Λ.real {0} * (l * (μ * sin θ₀ - cos θ₀)) / (m * r ^ 2) := by
      rw [eq_div_iff (by positivity), ← j3]; ring
    have e2 : m * (l * cos θ₀ * (ω 0 - ω₀)) = Λ.real {0} := by
      rw [← j2, i2, hv]; ring
    have e3 : m * (l * cos θ₀ * (Λ.real {0} * (l * (μ * sin θ₀ - cos θ₀)) / (m * r ^ 2))) =
        -(Λ.real {0} * (l ^ 2 / r ^ 2 * (cos θ₀ * (cos θ₀ - μ * sin θ₀)))) := by
      have : m / m = 1 := div_self hm.ne'
      linear_combination (-(Λ.real {0} * (l ^ 2 / r ^ 2 * (cos θ₀ * (cos θ₀ - μ * sin θ₀))))) * this
    rw [e1, e3] at e2
    rw [contactCoeff]
    linarith
  rcases mul_eq_zero.1 e with h | h
  · exact hpos.ne' h
  · exact hb.ne h

end WeakMotion

end LeanPainleve
