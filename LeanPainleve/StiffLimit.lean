import LeanPainleve.DivergingLimit

/-!
# Stiff contact with a negative coefficient

A normal force `N = k * max 0 (-y)` acts on a contact point at height `y`, whose vertical acceleration
is `p * N + b`. For `p < 0` and `b < 0` the force pulls the contact point deeper into the floor. The
impulse then grows so fast that the tangential velocity reaches zero within any given time, if the
stiffness `k` is large. This is the analytic part of `Compliance`.
-/

namespace LeanPainleve

open Real Set Filter Topology Metric

theorem le_of_deriv_le {f f' h h' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hh : ContinuousOn h (Icc 0 T)) (hf' : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hh' : ∀ t ∈ Ioo 0 T, HasDerivAt h (h' t) t) (hle : ∀ t ∈ Ioo 0 T, f' t ≤ h' t)
    (h0 : f 0 ≤ h 0) : f T ≤ h T := by
  have hm : MonotoneOn (fun t ↦ h t - f t) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hh.sub hf) (fun t ht ↦ ?_) fun t ht ↦ ?_ <;>
      rw [interior_Icc] at ht
    · exact ((hh' t ht).sub (hf' t ht)).differentiableAt.differentiableWithinAt
    · rw [((hh' t ht).fun_sub (hf' t ht)).deriv]
      linarith [hle t ht]
  have := hm (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only at this
  linarith

theorem tendsto_left_end {G : Type*} [TopologicalSpace G] {f : ℝ → G} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  rw [← nhdsWithin_Ioo_eq_nhdsGT hT]
  exact (hf 0 (left_mem_Icc.2 hT.le)).mono Ioo_subset_Icc_self

theorem tendsto_right_end {G : Type*} [TopologicalSpace G] {f : ℝ → G} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) : Tendsto f (𝓝[<] T) (𝓝 (f T)) := by
  rw [← nhdsWithin_Ioo_eq_nhdsLT hT]
  exact (hf T (right_mem_Icc.2 hT.le)).mono Ioo_subset_Icc_self

theorem norm_sub_le_of_deriv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x x' : ℝ → F}
    {B B' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hx : ContinuousOn x (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) (hx' : ∀ t ∈ Ioo 0 T, HasDerivAt x (x' t) t)
    (hB' : ∀ t ∈ Ioo 0 T, HasDerivAt B (B' t) t) (hle : ∀ t ∈ Ioo 0 T, ‖x' t‖ ≤ B' t) :
    ‖x T - x 0‖ ≤ B T - B 0 := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  -- on the inner intervals
  have key (s) (hs : s ∈ Ioo 0 T) (t) (ht : t ∈ Ioo 0 T) (hst : s ≤ t) :
      ‖x t - x s‖ ≤ B t - B s := norm_sub_le_of_deriv hx' hB' hle hs ht hst
  have h1 (t) (ht : t ∈ Ioo 0 T) : ‖x t - x 0‖ ≤ B t - B 0 := by
    refine le_of_tendsto_of_tendsto (((tendsto_left_end hT hx).const_sub (x t)).norm)
      ((tendsto_left_end hT hB).const_sub (B t)) ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact key s ⟨hs.1, hs.2.trans ht.2⟩ t ht hs.2.le
  refine le_of_tendsto_of_tendsto (((tendsto_right_end hT hx).sub_const (x 0)).norm)
    ((tendsto_right_end hT hB).sub_const (B 0)) ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht using h1 t ht

/-- A continuous function that starts below `M` and cannot reach `M` stays below `M`. -/
theorem lt_of_bootstrap {f : ℝ → ℝ} {T M : ℝ} (hf : ContinuousOn f (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, (∀ s ∈ Ico 0 t, f s ≤ M) → f t < M) : ∀ t ∈ Icc 0 T, f t < M := by
  by_contra! hc
  obtain ⟨t₁, ht₁, h1⟩ := hc
  obtain ⟨S, hS⟩ : ∃ S, S = Icc 0 T ∩ f ⁻¹' Ici M := ⟨_, rfl⟩
  have hcl : IsClosed S := by rw [hS]; exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨t₁, by rw [hS]; exact ⟨ht₁, h1⟩⟩
  have hbd : BddBelow S := ⟨0, fun t ht ↦ by rw [hS] at ht; exact ht.1.1⟩
  have h2 := hcl.csInf_mem hne hbd
  have h3 : sInf S ∈ Icc 0 T ∩ f ⁻¹' Ici M := by rw [← hS]; exact h2
  refine (h _ h3.1 fun s hs ↦ ?_).not_ge h3.2
  by_contra! h4
  have h5 : s ∈ S := by rw [hS]; exact ⟨⟨hs.1, hs.2.le.trans h3.1.2⟩, h4.le⟩
  exact (csInf_le hbd h5).not_gt hs.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The tangential velocity vanishes within any given time if the contact is stiff.** `q` and `w` are
the shape and its velocity, `v` is the tangential velocity, `y` and `z` are the height of the contact
point and its rate, and `P` is the impulse of the normal force. -/
theorem stiff_stop {U : Set E} (hU : IsOpen U) {A : E × E → E} {G : E → E} {D b : E × E → ℝ}
    {c p : E → ℝ} (hA : ContinuousOn A (U ×ˢ univ)) (hD : ContinuousOn D (U ×ˢ univ))
    (hb : ContinuousOn b (U ×ˢ univ)) (hG : ContinuousOn G U) (hc : ContinuousOn c U)
    (hp : ContinuousOn p U) {q₀ w₀ : E} (hq₀ : q₀ ∈ U) (hp0 : p q₀ < 0) (hb0 : b (q₀, w₀) < 0)
    (hc0 : 0 < c q₀) (v₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ k ≥ k₀, ∀ (q w : ℝ → E) (v y z P : ℝ → ℝ),
      ContinuousOn q (Ico 0 ε) → ContinuousOn w (Ico 0 ε) → ContinuousOn v (Ico 0 ε) →
      ContinuousOn y (Ico 0 ε) → ContinuousOn z (Ico 0 ε) → ContinuousOn P (Ico 0 ε) →
      q 0 = q₀ → w 0 = w₀ → v 0 = v₀ → y 0 = 0 → z 0 = 0 → P 0 = 0 →
      (∀ t ∈ Ioo 0 ε, HasDerivAt q (w t) t ∧
        HasDerivAt w (A (q t, w t) - (k * max 0 (-y t)) • G (q t)) t ∧
        HasDerivAt v (D (q t, w t) + k * max 0 (-y t) * c (q t)) t ∧ HasDerivAt y (z t) t ∧
        HasDerivAt z (p (q t) * (k * max 0 (-y t)) + b (q t, w t)) t ∧
        HasDerivAt P (k * max 0 (-y t)) t) → ¬ ∀ t ∈ Ico 0 ε, v t ≤ 0 := by
  -- constants
  have hU2 : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have hm : (q₀, w₀) ∈ U ×ˢ (univ : Set E) := ⟨hq₀, mem_univ _⟩
  obtain ⟨p₁, hp₁, hp1⟩ : ∃ p₁ > 0, p q₀ < -p₁ := ⟨-p q₀ / 2, by linarith, by linarith⟩
  obtain ⟨b₁, hb₁, hb1⟩ : ∃ b₁ > 0, b (q₀, w₀) < -b₁ :=
    ⟨-b (q₀, w₀) / 2, by linarith, by linarith⟩
  obtain ⟨c₁, hc₁, hc1⟩ : ∃ c₁ > 0, c₁ < c q₀ := ⟨c q₀ / 2, by linarith, by linarith⟩
  obtain ⟨G₁, hG₁, hG1⟩ : ∃ G₁ > 0, ‖G q₀‖ < G₁ :=
    ⟨‖G q₀‖ + 1, by positivity, by linarith⟩
  have e1 : ∀ᶠ q in 𝓝 q₀, q ∈ U ∧ p q < -p₁ ∧ c₁ < c q ∧ ‖G q‖ < G₁ :=
    (hU.eventually_mem hq₀).and (((hp.continuousAt (hU.mem_nhds hq₀)).eventually_lt_const hp1).and
      (((hc.continuousAt (hU.mem_nhds hq₀)).eventually_const_lt hc1).and
        ((hG.continuousAt (hU.mem_nhds hq₀)).norm.eventually_lt_const hG1)))
  have e2 : ∀ᶠ x in 𝓝 (q₀, w₀), b x < -b₁ :=
    (hb.continuousAt (hU2.mem_nhds hm)).eventually_lt_const hb1
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1 e1
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.1 e2
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ > 0, ρ < ρ₁ ∧ ρ < ρ₂ :=
    ⟨min ρ₁ ρ₂ / 2, by positivity, by linarith [min_le_left ρ₁ ρ₂, lt_min hρ₁ hρ₂],
      by linarith [min_le_right ρ₁ ρ₂, lt_min hρ₁ hρ₂]⟩
  have hq (q) (h : ‖q - q₀‖ ≤ ρ) : q ∈ U ∧ p q < -p₁ ∧ c₁ < c q ∧ ‖G q‖ < G₁ :=
    hball₁ q (mem_ball_iff_norm.2 (h.trans_lt hρ1))
  have hbw (q w) (h : ‖q - q₀‖ ≤ ρ) (h' : ‖w - w₀‖ ≤ ρ) : b (q, w) < -b₁ :=
    hball₂ (q, w) (mem_ball_iff_norm.2 (by
      rw [Prod.mk_sub_mk, Prod.norm_mk]; exact (max_le h h').trans_lt hρ2))
  obtain ⟨Pm, hPm⟩ : ∃ Pm, Pm = (|v₀| + 1) / c₁ := ⟨_, rfl⟩
  have hPm0 : 0 < Pm := by rw [hPm]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = G₁ * Pm + ρ + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hK : IsCompact (closedBall q₀ ρ ×ˢ closedBall w₀ R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKs : closedBall q₀ ρ ×ˢ closedBall w₀ R ⊆ U ×ˢ univ := fun x hx ↦
    ⟨(hq x.1 (mem_closedBall_iff_norm.1 hx.1)).1, mem_univ _⟩
  obtain ⟨CA, hCA⟩ := hK.exists_bound_of_continuousOn (hA.mono hKs)
  obtain ⟨CD, hCD⟩ := hK.exists_bound_of_continuousOn (hD.mono hKs)
  obtain ⟨CB, hCB⟩ := hK.exists_bound_of_continuousOn (hb.mono hKs)
  obtain ⟨C, hC0, hCA', hCD', hCB'⟩ : ∃ C > 0, CA ≤ C ∧ CD ≤ C ∧ CB ≤ C :=
    ⟨|CA| + |CD| + |CB| + 1, by positivity,
      by linarith [le_abs_self CA, abs_nonneg CD, abs_nonneg CB],
      by linarith [le_abs_self CD, abs_nonneg CA, abs_nonneg CB],
      by linarith [le_abs_self CB, abs_nonneg CA, abs_nonneg CD]⟩
  obtain ⟨η, hη⟩ : ∃ η, η = ρ / (2 * G₁) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hGη : G₁ * η = ρ / 2 := by rw [hη]; field_simp
  obtain ⟨T, hT, hTε, hT1, hT2, hT3, hT4⟩ : ∃ T > 0, T < ε ∧ C * T ≤ ρ / 2 ∧ C * T ≤ 1 ∧
      (‖w₀‖ + R) * T < ρ ∧ C * T ≤ p₁ * η / 2 := by
    have hlim (a : ℝ) {B : ℝ} (hB : 0 < B) : ∀ᶠ T in 𝓝[>] (0 : ℝ), a * T < B := by
      have : Tendsto (fun T : ℝ ↦ a * T) (𝓝 0) (𝓝 (a * 0)) := tendsto_id.const_mul a
      rw [mul_zero] at this
      exact (this.eventually_lt_const hB).filter_mono nhdsWithin_le_nhds
    obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((hlim 1 hε).and ((hlim C (half_pos hρ)).and ((hlim C one_pos).and
        ((hlim (‖w₀‖ + R) hρ).and (hlim C (half_pos (mul_pos hp₁ hη0)))))))).exists
    exact ⟨T, h1, by linarith, h3.le, h4.le, h5, h6.le⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = min b₁ (p₁ * η / (2 * T)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β ≤ b₁ := by rw [hβ]; exact min_le_left _ _
  have hβ2 : β * T ≤ p₁ * η / 2 := by
    have : β ≤ p₁ * η / (2 * T) := by rw [hβ]; exact min_le_right _ _
    calc β * T ≤ p₁ * η / (2 * T) * T := by gcongr
      _ = p₁ * η / 2 := by field_simp
  refine ⟨6 * Pm / (β * T ^ 3) + 1, fun k hk q w v y z P cq cw cv cy cz cP q0 w0 v0 y0 z0 P0 hode
    hv ↦ ?_⟩
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  -- restrict to `[0, T]`
  have hsub {t} (ht : t ∈ Icc 0 T) : Icc 0 t ⊆ Ico 0 ε := fun s hs ↦
    ⟨hs.1, (hs.2.trans ht.2).trans_lt hTε⟩
  have hsub' {t} (ht : t ∈ Icc 0 T) {s} (hs : s ∈ Ioo 0 t) : s ∈ Ioo 0 ε :=
    ⟨hs.1, (hs.2.le.trans ht.2).trans_lt hTε⟩
  have hN (t) : 0 ≤ k * max 0 (-y t) := mul_nonneg hk0.le (le_max_left _ _)
  have hPmono {s t} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ∈ Icc 0 T) : P s ≤ P t := by
    have : MonotoneOn P (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cP.mono (hsub ht)) (fun u hu ↦ ?_)
        fun u hu ↦ ?_ <;> rw [interior_Icc] at hu
      · exact (hode u (hsub' ht hu)).2.2.2.2.2.differentiableAt.differentiableWithinAt
      · rw [(hode u (hsub' ht hu)).2.2.2.2.2.deriv]; exact hN u
    exact this ⟨hs, hst⟩ ⟨ht.1, le_rfl⟩ hst
  have hP0 {t} (ht : t ∈ Icc 0 T) : 0 ≤ P t := by
    rw [← P0]; exact hPmono le_rfl ht.1 ht
  have cid {a : ℝ} {S : Set ℝ} : ContinuousOn (fun t : ℝ ↦ a * t) S := by fun_prop
  have did (a t : ℝ) : HasDerivAt (fun t : ℝ ↦ a * t) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  -- estimates while the state is in the region
  have est (t) (ht : t ∈ Icc 0 T)
      (hreg : ∀ s ∈ Ioo 0 t, ‖q s - q₀‖ ≤ ρ ∧ ‖w s - w₀‖ ≤ R) :
      P t ≤ Pm ∧ ‖w t - w₀‖ ≤ C * t + G₁ * P t ∧ ‖q t - q₀‖ < ρ := by
    have hin (s) (hs : s ∈ Ioo 0 t) : (q s, w s) ∈ closedBall q₀ ρ ×ˢ closedBall w₀ R :=
      ⟨mem_closedBall_iff_norm.2 (hreg s hs).1, mem_closedBall_iff_norm.2 (hreg s hs).2⟩
    have hCt : C * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hC0.le).trans hT2
    refine ⟨?_, ?_, ?_⟩
    · have h1 : v₀ + (-C * t + c₁ * P t) ≤ v t := by
        refine le_of_deriv_le (f := fun t ↦ v₀ + (-C * t + c₁ * P t)) ht.1
          (continuousOn_const.add (cid.add (continuousOn_const.mul (cP.mono (hsub ht)))))
          (cv.mono (hsub ht))
          (fun s hs ↦ ((did (-C) s).add
            ((hode s (hsub' ht hs)).2.2.2.2.2.const_mul c₁)).const_add v₀)
          (fun s hs ↦ (hode s (hsub' ht hs)).2.2.1) (fun s hs ↦ ?_) (by simp [P0, v0])
        have h2 := (abs_le.1 ((hCD _ (hin s hs)).trans hCD')).1
        have h3 := mul_le_mul_of_nonneg_left (hq _ (hreg s hs).1).2.2.1.le (hN s)
        linarith
      have h2 := hv t ⟨ht.1, ht.2.trans_lt hTε⟩
      rw [hPm, le_div_iff₀ hc₁]
      linarith [neg_abs_le v₀]
    · have h1 : ‖w t - w 0‖ ≤ (C * t + G₁ * P t) - (C * 0 + G₁ * P 0) := by
        refine norm_sub_le_of_deriv_le (B := fun t ↦ C * t + G₁ * P t) ht.1 (cw.mono (hsub ht))
          (cid.add (continuousOn_const.mul (cP.mono (hsub ht))))
          (fun s hs ↦ (hode s (hsub' ht hs)).2.1)
          (fun s hs ↦ (did C s).add ((hode s (hsub' ht hs)).2.2.2.2.2.const_mul G₁)) fun s hs ↦ ?_
        have h2 := (hCA _ (hin s hs)).trans hCA'
        have h3 := mul_le_mul_of_nonneg_left (hq _ (hreg s hs).1).2.2.2.le (hN s)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_eq_abs, abs_of_nonneg (hN s)]
        linarith
      rw [w0, P0] at h1
      simpa using h1
    · have h1 : ‖q t - q 0‖ ≤ (‖w₀‖ + R) * t - (‖w₀‖ + R) * 0 := by
        refine norm_sub_le_of_deriv_le (B := fun t ↦ (‖w₀‖ + R) * t) ht.1 (cq.mono (hsub ht)) cid
          (fun s hs ↦ (hode s (hsub' ht hs)).1) (fun s _ ↦ did _ s) fun s hs ↦ ?_
        have h2 := norm_le_norm_add_norm_sub' (w s) w₀
        linarith [(hreg s hs).2]
      rw [q0] at h1
      have h2 := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ ‖w₀‖ + R by positivity)
      linarith
  have hreg : ∀ t ∈ Icc 0 T, max (‖q t - q₀‖ / ρ) (‖w t - w₀‖ / R) < 1 := by
    refine lt_of_bootstrap ?_ fun t ht h ↦ ?_
    · have hs := hsub (right_mem_Icc.2 hT.le)
      exact (((cq.mono hs).sub continuousOn_const).norm.div_const _).sup
        (((cw.mono hs).sub continuousOn_const).norm.div_const _)
    · obtain ⟨h1, h2, h3⟩ := est t ht fun s hs ↦ by
        obtain ⟨h1, h2⟩ := max_le_iff.1 (h s ⟨hs.1.le, hs.2⟩)
        exact ⟨(div_le_one hρ).1 h1, (div_le_one hR0).1 h2⟩
      refine max_lt ((div_lt_one hρ).2 h3) ((div_lt_one hR0).2 ?_)
      have h4 := mul_le_mul_of_nonneg_left ht.2 hC0.le
      have h5 := mul_le_mul_of_nonneg_left h1 hG₁.le
      linarith
  have hreg' (t) (ht : t ∈ Icc 0 T) : ‖q t - q₀‖ ≤ ρ ∧ ‖w t - w₀‖ ≤ R :=
    ⟨((div_lt_one hρ).1 ((le_max_left _ _).trans_lt (hreg t ht))).le,
      ((div_lt_one hR0).1 ((le_max_right _ _).trans_lt (hreg t ht))).le⟩
  have hreg'' {t} (ht : t ∈ Icc 0 T) (s) (hs : s ∈ Ioo 0 t) : ‖q s - q₀‖ ≤ ρ ∧ ‖w s - w₀‖ ≤ R :=
    hreg' s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  -- the contact point moves down
  have hz (t) (ht : t ∈ Icc 0 T) : z t ≤ -β * t := by
    rcases le_or_gt (P t) η with hPt | hPt
    · have h1 : z t ≤ -b₁ * t := by
        refine le_of_deriv_le (h := fun t ↦ -b₁ * t) ht.1 (cz.mono (hsub ht)) cid
          (fun s hs ↦ (hode s (hsub' ht hs)).2.2.2.2.1) (fun s _ ↦ did _ s) (fun s hs ↦ ?_)
          (by simp [z0])
        have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have h2 := (est s hs' (hreg'' hs')).2.1
        have h3 := mul_le_mul_of_nonneg_left ((hPmono hs.1.le hs.2.le ht).trans hPt) hG₁.le
        have h4 := mul_le_mul_of_nonneg_left hs'.2 hC0.le
        have h5 := hbw _ _ (hreg' s hs').1 (show ‖w s - w₀‖ ≤ ρ by linarith)
        have h6 := mul_nonpos_of_nonpos_of_nonneg
          (show p (q s) ≤ 0 by linarith [(hq _ (hreg' s hs').1).2.1]) (hN s)
        linarith
      have h2 := mul_le_mul_of_nonneg_right hβ1 ht.1
      linarith
    · have h1 : z t ≤ -p₁ * P t + C * t := by
        refine le_of_deriv_le (h := fun t ↦ -p₁ * P t + C * t) ht.1 (cz.mono (hsub ht))
          ((continuousOn_const.mul (cP.mono (hsub ht))).add cid)
          (fun s hs ↦ (hode s (hsub' ht hs)).2.2.2.2.1)
          (fun s hs ↦ ((hode s (hsub' ht hs)).2.2.2.2.2.const_mul (-p₁)).add (did C s))
          (fun s hs ↦ ?_) (by simp [z0, P0])
        have h2 := hreg'' ht s hs
        have h3 := (abs_le.1 ((hCB (q s, w s) ⟨mem_closedBall_iff_norm.2 h2.1,
          mem_closedBall_iff_norm.2 h2.2⟩).trans hCB')).2
        have h4 := mul_le_mul_of_nonneg_right (hq _ h2.1).2.1.le (hN s)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hPt.le hp₁.le
      have h3 := mul_le_mul_of_nonneg_left ht.2 hC0.le
      have h4 := mul_le_mul_of_nonneg_left ht.2 hβ0.le
      linarith
  have hy (t) (ht : t ∈ Icc 0 T) : y t ≤ -β * t ^ 2 / 2 := by
    refine le_of_deriv_le (h := fun t ↦ -β * t ^ 2 / 2) (h' := fun t ↦ -β * t) ht.1
      (cy.mono (hsub ht)) (by fun_prop) (fun s hs ↦ (hode s (hsub' ht hs)).2.2.2.1) (fun s _ ↦ ?_)
      (fun s hs ↦ hz s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (by simp [y0])
    refine (((hasDerivAt_pow 2 s).const_mul (-β)).div_const 2).congr_deriv ?_
    push_cast; ring
  have hPT : k * β * T ^ 3 / 6 ≤ P T := by
    have ht := right_mem_Icc.2 hT.le
    refine le_of_deriv_le (f := fun t ↦ k * β * t ^ 3 / 6) (f' := fun t ↦ k * (β * t ^ 2 / 2)) hT.le
      (by fun_prop) (cP.mono (hsub ht)) (fun s _ ↦ ?_)
      (fun s hs ↦ (hode s (hsub' ht hs)).2.2.2.2.2) (fun s hs ↦ ?_) (by simp [P0])
    · refine (((hasDerivAt_pow 3 s).const_mul (k * β)).div_const 6).congr_deriv ?_
      push_cast; ring
    · have h1 := hy s ⟨hs.1.le, hs.2.le⟩
      gcongr
      exact le_max_of_le_right (by linarith)
  have hfin := (est T (right_mem_Icc.2 hT.le) (hreg'' (right_mem_Icc.2 hT.le))).1
  have h1 : 6 * Pm / (β * T ^ 3) < k := by linarith
  rw [div_lt_iff₀ (by positivity)] at h1
  linarith

end LeanPainleve
