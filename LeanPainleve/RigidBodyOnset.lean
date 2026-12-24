import LeanPainleve.RigidBodyCritical

/-!
# Every rigid body in space has diverging forces from `μMin` on

For every `μ > μMin` a rigid body in space has singular states at which the contact force turns the
sliding direction towards the paradox. If the two larger eigenvalues of the response are different,
there are also singular states at which it turns the direction away. If they are equal, as for a rod,
all singular states are of the first kind, up to those with the sliding direction of the onset.
-/

namespace LeanPainleve

open Real Set Filter Topology
open scoped RealInnerProductSpace

/-- Last zero of a continuous function that changes its sign from positive to negative. -/
theorem exists_crossing {F : ℝ → ℝ} (hF : Continuous F) {a b : ℝ} (hab : a < b) (ha : 0 < F a)
    (hb : F b < 0) : ∃ t ∈ Ioo a b, F t = 0 ∧ ∀ᶠ s in 𝓝[>] t, F s < 0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = Icc a b ∩ F ⁻¹' Ici 0 := ⟨_, rfl⟩
  have hcl : IsClosed S := by rw [hS]; exact isClosed_Icc.inter (isClosed_Ici.preimage hF)
  have hne : S.Nonempty := ⟨a, by rw [hS]; exact ⟨left_mem_Icc.2 hab.le, ha.le⟩⟩
  have hbd : BddAbove S := ⟨b, fun t ht ↦ by rw [hS] at ht; exact ht.1.2⟩
  have h1 : sSup S ∈ Icc a b ∩ F ⁻¹' Ici 0 := by rw [← hS]; exact hcl.csSup_mem hne hbd
  have h2 : sSup S < b := h1.1.2.lt_of_ne fun h ↦ by
    have := h1.2; rw [h] at this; exact this.not_gt hb
  have h3 : ∀ᶠ s in 𝓝[>] (sSup S), F s < 0 := by
    filter_upwards [Ioo_mem_nhdsGT h2] with s hs
    by_contra! h
    have : s ∈ S := by rw [hS]; exact ⟨⟨h1.1.1.trans hs.1.le, hs.2.le⟩, h⟩
    exact (le_csSup hbd this).not_gt hs.1
  have h4 : F (sSup S) = 0 := by
    refine le_antisymm (le_of_tendsto (hF.continuousAt.mono_left nhdsWithin_le_nhds)
      (h3.mono fun _ h ↦ h.le)) h1.2
  refine ⟨sSup S, ⟨h1.1.1.lt_of_ne fun h ↦ ?_, h2⟩, h4, h3⟩
  rw [← h] at h4
  exact ha.ne' h4

namespace RigidBody

variable {B : RigidBody} {g μ : ℝ} {n : V3}

/-- A state in the direction `q u + β e`, where `u` is the direction of `side n` and `e` is horizontal
and perpendicular to `u`, is singular if `q` fits to `μ`. -/
theorem singular_state (hn : ⟪n, n⟫ = 1) {k : ℝ} {u e : V3} (hc : B.side n = k • u)
    (hu : ⟪u, u⟫ = 1) (he : ⟪e, e⟫ = 1) (hue : ⟪u, e⟫ = 0) (hnu : ⟪n, u⟫ = 0) (hne : ⟪n, e⟫ = 0)
    {q β : ℝ} (hq : q ^ 2 + β ^ 2 = 1) (hP : ⟪n, B.resp n⟫ = μ * (q * k)) :
    ⟪n, q • u + β • e⟫ = 0 ∧ q • u + β • e ≠ 0 ∧ B.slipCoeff μ n (q • u + β • e) = 0 ∧
      B.turnRate μ n (q • u + β • e) = μ * (k * β * (k * β - μ * (q * β *
        (⟪B.resp u, u⟫ - ⟪B.resp e, e⟫) - (q ^ 2 - β ^ 2) * ⟪B.resp u, e⟫))) := by
  have heu : ⟪e, u⟫ = 0 := by rw [real_inner_comm, hue]
  obtain ⟨v, hv⟩ : ∃ v, v = q • u + β • e := ⟨_, rfl⟩
  have hnv : ⟪n, v⟫ = 0 := by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right, hnu, hne]; ring
  have hvv : ⟪v, v⟫ = 1 := by
    rw [hv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hu, he,
      hue, heu]
    linarith
  have hv1 : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hvv
    have h1 : (‖v‖ - 1) * (‖v‖ + 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 h1).resolve_right (by linarith [norm_nonneg v])]
  have hvn : ⟪v, n⟫ = 0 := by rw [real_inner_comm, hnv]
  have hr : B.resp n = k • u + ⟪n, B.resp n⟫ • n := by rw [← hc, side]; abel
  have hvr : ⟪v, B.resp n⟫ = q * k := by
    rw [hr, inner_add_right, real_inner_smul_right, real_inner_smul_right, hvn, hv, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hu, heu]; ring
  have hp : B.slipCoeff μ n v = 0 := by rw [slipCoeff_eq, hv1, hvr, hP]; ring
  rw [← hv]
  refine ⟨hnv, norm_ne_zero_iff.1 (by rw [hv1]; norm_num), hp, ?_⟩
  rw [← turnForm_eq B.resp μ k q β hu hue (by rw [B.resp_symm, real_inner_comm]) hq, ← hv, turnRate,
    turnForm, hv1]
  have hp' : ⟪n, B.resp n - μ • B.resp v⟫ = 0 := by
    have := hp
    rw [slipCoeff, hv1, map_sub, map_smul, div_one] at this
    exact this
  have hvc : ⟪v, k • u⟫ = q * k := by
    rw [← hc, side, inner_sub_right, real_inner_smul_right, hvn, hvr]; ring
  have h1 : k • u = B.resp n - ⟪n, B.resp n⟫ • n := by rw [← hc, side]
  have hX : ⟪n, B.resp n - (q * k) • v⟫ = ⟪n, B.resp n⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hnv]; ring
  have hY : ⟪B.resp n - μ • B.resp v, n⟫ = 0 := by rw [real_inner_comm, hp']
  rw [hvc, hvr, map_sub, map_smul, h1]
  have h2 : B.resp n - ⟪n, B.resp n⟫ • n - μ • B.resp v =
      (B.resp n - μ • B.resp v) - ⟪n, B.resp n⟫ • n := by abel
  have h3 : B.resp n - ⟪n, B.resp n⟫ • n - (q * k) • v =
      (B.resp n - (q * k) • v) - ⟪n, B.resp n⟫ • n := by abel
  rw [h2, h3]
  have gen (A X : V3) (a : ℝ) (hA : ⟪A, n⟫ = 0) (hX : ⟪n, X⟫ = a) :
      ⟪A - a • n, X - a • n⟫ = ⟪A, X⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, hA, hX, hn]
    ring
  rw [gen _ _ _ hY hX]
  simp only [one_pow, div_one]

/-- Coordinates of the response in the axes. -/
theorem Axes.coords {u₁ u₂ u₃ : V3} {l₂ : ℝ} (h : B.Axes u₁ u₂ u₃ l₂) (x y z : ℝ) :
    (⟪x • u₁ + y • u₂ + z • u₃, x • u₁ + y • u₂ + z • u₃⟫ = x ^ 2 + y ^ 2 + z ^ 2) ∧
    B.resp (x • u₁ + y • u₂ + z • u₃) =
      (1 / B.mass * x) • u₁ + (l₂ * y) • u₂ + (‖B.resp‖ * z) • u₃ ∧
    ∀ x' y' z' : ℝ, ⟪x • u₁ + y • u₂ + z • u₃, x' • u₁ + y' • u₂ + z' • u₃⟫ =
      x * x' + y * y' + z * z' := by
  have h21 : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm, h.h12]
  have h31 : ⟪u₃, u₁⟫ = 0 := by rw [real_inner_comm, h.h13]
  have h32 : ⟪u₃, u₂⟫ = 0 := by rw [real_inner_comm, h.h23]
  have key (x' y' z' : ℝ) : ⟪x • u₁ + y • u₂ + z • u₃, x' • u₁ + y' • u₂ + z' • u₃⟫ =
      x * x' + y * y' + z * z' := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.h11,
      h.h22, h.h33, h.h12, h.h13, h.h23, h21, h31, h32]; ring
  refine ⟨by rw [key]; ring, ?_, key⟩
  simp only [map_add, map_smul, h.e1, h.e2, h.e3, smul_smul, mul_comm]

theorem Axes.inner_d {u₁ u₂ u₃ : V3} {l₂ : ℝ} (h : B.Axes u₁ u₂ u₃ l₂) (x y z : ℝ) :
    ⟪x • u₁ + y • u₂ + z • u₃, B.d⟫ = x * ⟪u₁, B.d⟫ := by
  have key {u : V3} {l : ℝ} (hu : B.resp u = l • u) (hl : 1 / B.mass < l) : ⟪u, B.d⟫ = 0 := by
    have h1 := B.resp_symm u B.d
    rw [hu, resp_d, real_inner_smul_left, real_inner_smul_right] at h1
    have h2 : (l - 1 / B.mass) * ⟪u, B.d⟫ = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (by linarith)
  simp only [inner_add_left, real_inner_smul_left, key h.e2 h.lt, key h.e3 (h.lt.trans_le h.le)]
  ring

/-- If the two larger eigenvalues are different, the coupling of `eventually_turn_sign` vanishes only
for normals in a coordinate plane of the axes. -/
theorem coupling_ne {u₁ u₂ u₃ : V3} {l₂ : ℝ} (h : B.Axes u₁ u₂ u₃ l₂) (hl : l₂ < ‖B.resp‖)
    (hn : ⟪n, n⟫ = 1) (h1 : ⟪u₁, n⟫ ≠ 0) (h2 : ⟪u₂, n⟫ ≠ 0) (h3 : ⟪u₃, n⟫ ≠ 0) {k : ℝ} {u : V3}
    (hc : B.side n = k • u) (hu : ⟪u, u⟫ = 1) (hnu : ⟪n, u⟫ = 0) : ⟪B.resp u, n ×₃ u⟫ ≠ 0 := by
  intro h0
  obtain ⟨e, he⟩ : ∃ e, e = n ×₃ u := ⟨_, rfl⟩
  have hne : ⟪n, e⟫ = 0 := by rw [he, inner_cross_self_left]
  have hue : ⟪u, e⟫ = 0 := by rw [he, inner_cross_self_right]
  have hee : ⟪e, e⟫ = 1 := by rw [he, inner_cross_cross, hn, hu, hnu]; ring
  rw [← he] at h0
  have hr : B.resp n = k • u + ⟪n, B.resp n⟫ • n := by rw [← hc, side]; abel
  have hen : ⟪B.resp e, n⟫ = 0 := by
    rw [B.resp_symm, real_inner_comm, hr, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hue, hne]; ring
  have heu : ⟪B.resp e, u⟫ = 0 := by rw [B.resp_symm, real_inner_comm, h0]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ⟪B.resp e, e⟫ := ⟨_, rfl⟩
  have heig : B.resp e = κ • e := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), norm_sq_frame hn hu hnu, ← he]
    simp only [inner_sub_left, real_inner_smul_left, hen, heu, ← hκ, hee, real_inner_comm n e,
      real_inner_comm u e, hne, hue]
    ring
  have hp {w : V3} {l : ℝ} (hw : B.resp w = l • w) : (l - κ) * ⟪w, e⟫ = 0 := by
    have := B.resp_symm w e
    rw [hw, heig, real_inner_smul_left, real_inner_smul_right] at this
    linarith
  have q1 := hp h.e1; have q2 := hp h.e2; have q3 := hp h.e3
  have hs : ⟪u₁, e⟫ * ⟪u₁, n⟫ + ⟪u₂, e⟫ * ⟪u₂, n⟫ + ⟪u₃, e⟫ * ⟪u₃, n⟫ = 0 := by
    have := hne
    rw [real_inner_comm, h.expand e, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left] at this
    exact this
  have l1 := h.lt
  by_cases p1 : ⟪u₁, e⟫ = 0
  · by_cases p2 : ⟪u₂, e⟫ = 0
    · have p3 : ⟪u₃, e⟫ = 0 := by
        rw [p1, p2] at hs
        exact (mul_eq_zero.1 (by linarith : ⟪u₃, e⟫ * ⟪u₃, n⟫ = 0)).resolve_right h3
      have := h.expand e
      rw [p1, p2, p3] at this
      rw [this] at hee
      simp at hee
    · have hκ2 := (mul_eq_zero.1 q2).resolve_right p2
      have p3 : ⟪u₃, e⟫ = 0 := (mul_eq_zero.1 q3).resolve_left (by linarith)
      rw [p1, p3] at hs
      exact mul_ne_zero p2 h2 (by linarith)
  · have hκ1 := (mul_eq_zero.1 q1).resolve_right p1
    have p2 : ⟪u₂, e⟫ = 0 := (mul_eq_zero.1 q2).resolve_left (by linarith)
    have p3 : ⟪u₃, e⟫ = 0 := (mul_eq_zero.1 q3).resolve_left (by linarith)
    rw [p2, p3] at hs
    exact mul_ne_zero p1 h1 (by linarith)

/-- The normal in coordinates: normal and tangential response. -/
theorem Axes.response_coords {u₁ u₂ u₃ : V3} {l₂ : ℝ} (h : B.Axes u₁ u₂ u₃ l₂) {x y z : ℝ}
    (hn : n = x • u₁ + y • u₂ + z • u₃) (h1 : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ⟪n, n⟫ = 1 ∧ ⟪n, B.resp n⟫ = 1 / B.mass * x ^ 2 + l₂ * y ^ 2 + ‖B.resp‖ * z ^ 2 ∧
    ‖B.side n‖ ^ 2 = (1 / B.mass) ^ 2 * x ^ 2 + l₂ ^ 2 * y ^ 2 + ‖B.resp‖ ^ 2 * z ^ 2 -
      (1 / B.mass * x ^ 2 + l₂ * y ^ 2 + ‖B.resp‖ * z ^ 2) ^ 2 := by
  obtain ⟨c1, c2, c3⟩ := h.coords x y z
  have e1 : ⟪n, n⟫ = 1 := by rw [hn, c1, h1]
  have e2 : ⟪n, B.resp n⟫ = 1 / B.mass * x ^ 2 + l₂ * y ^ 2 + ‖B.resp‖ * z ^ 2 := by
    rw [hn, c2, c3]; ring
  refine ⟨e1, e2, ?_⟩
  rw [side_sq e1, e2, hn, c2, (h.coords _ _ _).1]
  ring

/-- Attracting singular states for `λ₁ + λ₃ < 2 λ₂`: the normal is that of the onset. -/
theorem exists_attracting_of_large (hμ : B.μMin < μ) {u₁ u₂ u₃ : V3} {l₂ : ℝ}
    (h : B.Axes u₁ u₂ u₃ l₂) (hl : 1 / B.mass + ‖B.resp‖ < 2 * l₂) :
    ∃ n v, ⟪n, n⟫ = 1 ∧ 0 < ⟪n, B.d⟫ ∧ ⟪n, v⟫ = 0 ∧ v ≠ 0 ∧ B.slipCoeff μ n v = 0 ∧
      0 < B.turnRate μ n v := by
  obtain ⟨l₁, hl₁⟩ : ∃ l, l = 1 / B.mass := ⟨_, rfl⟩
  obtain ⟨l₃, hl₃⟩ : ∃ l, l = ‖B.resp‖ := ⟨_, rfl⟩
  have hm : 0 < l₁ := by rw [hl₁]; exact one_div_pos.2 B.mass_pos
  have h13 : l₁ < l₃ := by rw [hl₁, hl₃]; exact B.lt_norm_resp
  have hs : 0 < l₁ + l₃ := by linarith
  have h3 : 0 < l₃ := by linarith
  have hμ0 := B.μMin_pos
  obtain ⟨x, hx⟩ : ∃ x, x = √(l₃ / (l₁ + l₃)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = √(l₁ / (l₁ + l₃)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hz0 : 0 < z := by rw [hz]; positivity
  have hx2 : x ^ 2 = l₃ / (l₁ + l₃) := by rw [hx, sq_sqrt (by positivity)]
  have hz2 : z ^ 2 = l₁ / (l₁ + l₃) := by rw [hz, sq_sqrt (by positivity)]
  have hxz : x ^ 2 + (0 : ℝ) ^ 2 + z ^ 2 = 1 := by rw [hx2, hz2]; field_simp; ring
  obtain ⟨n, hn⟩ : ∃ n, n = x • u₁ + (0 : ℝ) • u₂ + z • u₃ := ⟨_, rfl⟩
  obtain ⟨e1, e2, e3⟩ := h.response_coords hn hxz
  rw [← hl₁, ← hl₃] at e2 e3
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪n, B.resp n⟫ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (l₃ - l₁) * (x * z) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact mul_pos (by linarith) (mul_pos hx0 hz0)
  have ha' : a = 2 * (l₁ * l₃) / (l₁ + l₃) := by rw [ha, e2, hx2, hz2]; field_simp; ring
  have hxz' : x * z = √(l₁ * l₃) / (l₁ + l₃) := by
    rw [hx, hz, ← sqrt_mul (by positivity)]
    rw [show l₃ / (l₁ + l₃) * (l₁ / (l₁ + l₃)) = l₁ * l₃ / (l₁ + l₃) ^ 2 by field_simp,
      sqrt_div (by positivity), sqrt_sq hs.le]
  have hak : a = B.μMin * k := by
    have h5 := sq_sqrt (mul_pos hm h3).le
    have h6 : l₃ - l₁ ≠ 0 := by linarith
    rw [ha', hk, hxz', μMin, ← hl₁, ← hl₃]
    field_simp
    linarith
  -- the direction of the tangential response
  obtain ⟨u, hu⟩ : ∃ u, u = (-z) • u₁ + (0 : ℝ) • u₂ + x • u₃ := ⟨_, rfl⟩
  have huu : ⟪u, u⟫ = 1 := by rw [hu, (h.coords _ _ _).1]; linarith
  have hnu : ⟪n, u⟫ = 0 := by rw [hn, hu, (h.coords _ _ _).2.2]; ring
  have he2 : u₂ = (0 : ℝ) • u₁ + (1 : ℝ) • u₂ + (0 : ℝ) • u₃ := by simp
  have hnu2 : ⟪n, u₂⟫ = 0 := by rw [he2, hn, (h.coords _ _ _).2.2]; ring
  have huu2 : ⟪u, u₂⟫ = 0 := by rw [he2, hu, (h.coords _ _ _).2.2]; ring
  have hc : B.side n = k • u := by
    have h5 : x ^ 2 = 1 - z ^ 2 := by linarith
    have h6 (p q p' q' : ℝ) (h7 : p = p') (h8 : q = q') :
        p • u₁ + q • u₃ = p' • u₁ + q' • u₃ := by rw [h7, h8]
    have h9 : B.side n = (l₁ * x - a * x) • u₁ + (l₃ * z - a * z) • u₃ := by
      rw [side, ← ha, hn, (h.coords _ _ _).2.1, ← hl₁, ← hl₃]
      simp only [zero_smul, mul_zero, add_zero, smul_add, smul_smul, sub_smul]
      abel
    have h10 : k • u = (k * -z) • u₁ + (k * x) • u₃ := by
      rw [hu]; simp only [zero_smul, add_zero, smul_add, smul_smul]
    rw [h9, h10]
    refine h6 _ _ _ _ ?_ ?_
    · rw [ha, e2, hk]; linear_combination (-(l₁ * x)) * hxz
    · rw [ha, e2, hk]; linear_combination (-(l₃ * z)) * hxz
  have hru : ⟪B.resp u, u⟫ = l₁ * z ^ 2 + l₃ * x ^ 2 := by
    rw [hu, (h.coords _ _ _).2.1, (h.coords _ _ _).2.2, ← hl₁, ← hl₃]; ring
  have hru2 : ⟪B.resp u, u₂⟫ = 0 := by
    rw [he2, hu, (h.coords _ _ _).2.1, (h.coords _ _ _).2.2]; ring
  have hr2 : ⟪B.resp u₂, u₂⟫ = l₂ := by rw [h.e2, real_inner_smul_left, h.h22, mul_one]
  have hμp : 0 < μ := hμ0.trans hμ
  obtain ⟨q, hq⟩ : ∃ q, q = B.μMin / μ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rwa [hq, div_lt_one hμp]
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hqβ : q ^ 2 + √(1 - q ^ 2) ^ 2 = 1 := by rw [sq_sqrt hq2.le]; ring
  have hP : ⟪n, B.resp n⟫ = μ * (q * k) := by rw [← ha, hak, hq]; field_simp
  obtain ⟨g1, g2, g3, g4⟩ := singular_state e1 hc huu h.h22 huu2 hnu hnu2 hqβ hP
  refine ⟨n, _, e1, ?_, g1, g2, g3, ?_⟩
  · rw [hn, h.inner_d]; exact mul_pos hx0 h.side
  · rw [g4, hru, hr2, hru2]
    have h5 : k ^ 2 - a * (l₁ * z ^ 2 + l₃ * x ^ 2 - l₂) = l₁ * l₃ * (2 * l₂ - l₁ - l₃) / (l₁ + l₃) := by
      have h6 : k ^ 2 = (l₃ - l₁) ^ 2 * (x ^ 2 * z ^ 2) := by rw [hk]; ring
      rw [h6, ha', hx2, hz2]; field_simp; ring
    have h7 : 0 < k ^ 2 - a * (l₁ * z ^ 2 + l₃ * x ^ 2 - l₂) := by
      rw [h5]
      exact div_pos (mul_pos (mul_pos hm h3) (by rw [hl₁, hl₃]; linarith)) hs
    have h8 : k * √(1 - q ^ 2) * (k * √(1 - q ^ 2) - μ * (q * √(1 - q ^ 2) *
        (l₁ * z ^ 2 + l₃ * x ^ 2 - l₂) - (q ^ 2 - √(1 - q ^ 2) ^ 2) * 0)) =
        √(1 - q ^ 2) ^ 2 * (k ^ 2 - a * (l₁ * z ^ 2 + l₃ * x ^ 2 - l₂)) := by
      rw [ha, hP]; ring
    rw [h8]
    have := sqrt_pos.2 hq2
    positivity

/-- For different larger eigenvalues there are singular states of both kinds. -/
theorem exists_both_of_lt (hμ : B.μMin < μ) {u₁ u₂ u₃ : V3} {l₂ : ℝ} (h : B.Axes u₁ u₂ u₃ l₂)
    (hl : l₂ < ‖B.resp‖) : ∃ n, ⟪n, n⟫ = 1 ∧ 0 < ⟪n, B.d⟫ ∧
      (∃ v, ⟪n, v⟫ = 0 ∧ v ≠ 0 ∧ B.slipCoeff μ n v = 0 ∧ 0 < B.turnRate μ n v) ∧
      ∃ v, ⟪n, v⟫ = 0 ∧ v ≠ 0 ∧ B.slipCoeff μ n v = 0 ∧ B.turnRate μ n v < 0 := by
  obtain ⟨l₁, hl₁⟩ : ∃ l, l = 1 / B.mass := ⟨_, rfl⟩
  obtain ⟨l₃, hl₃⟩ : ∃ l, l = ‖B.resp‖ := ⟨_, rfl⟩
  have hm : 0 < l₁ := by rw [hl₁]; exact one_div_pos.2 B.mass_pos
  have h13 : l₁ < l₃ := by rw [hl₁, hl₃]; exact B.lt_norm_resp
  have h3 : 0 < l₃ := by linarith
  have hs : 0 < l₁ + l₃ := by linarith
  have hμp : 0 < μ := B.μMin_pos.trans hμ
  have h12 : l₁ < l₂ := by rw [hl₁]; exact h.lt
  -- normal response minus `μ` times tangential response, as squares, along a curve of normals
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ → ℝ, Φ = fun ε t ↦ (l₁ * (1 - ε - t) + l₂ * ε + l₃ * t) ^ 2 -
    μ ^ 2 * (l₁ ^ 2 * (1 - ε - t) + l₂ ^ 2 * ε + l₃ ^ 2 * t -
      (l₁ * (1 - ε - t) + l₂ * ε + l₃ * t) ^ 2) := ⟨_, rfl⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t, t = l₁ / (l₁ + l₃) := ⟨_, rfl⟩
  have ht00 : 0 < t₀ := by rw [ht₀]; positivity
  have ht01 : t₀ < 1 := by rw [ht₀, div_lt_one hs]; linarith
  have hneg : Φ 0 t₀ < 0 := by
    have h5 : 4 * (l₁ * l₃) < μ ^ 2 * (l₃ - l₁) ^ 2 := by
      have h6 : 0 < l₃ - l₁ := by linarith
      have h7 := hμ
      rw [μMin, ← hl₁, ← hl₃, div_lt_iff₀ h6] at h7
      have h8 := mul_self_lt_mul_self (by positivity) h7
      have h9 := mul_self_sqrt (mul_pos hm h3).le
      linarith
    have h6 : Φ 0 t₀ = l₁ * l₃ / (l₁ + l₃) ^ 2 * (4 * (l₁ * l₃) - μ ^ 2 * (l₃ - l₁) ^ 2) := by
      rw [hΦ, ht₀]; field_simp; ring
    rw [h6]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hpos : 0 < Φ 0 0 := by
    have : Φ 0 0 = l₁ ^ 2 := by rw [hΦ]; ring
    rw [this]; positivity
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Φ ε t₀ < 0 ∧ 0 < Φ ε ε ∧ ε < t₀ ∧ ε < 1 - t₀ ∧ 0 < ε := by
    have c1 : Continuous fun ε ↦ Φ ε t₀ := by rw [hΦ]; fun_prop
    have c2 : Continuous fun ε ↦ Φ ε ε := by rw [hΦ]; fun_prop
    refine ((c1.tendsto 0).eventually_lt_const hneg |>.filter_mono nhdsWithin_le_nhds).and
      (((c2.tendsto 0).eventually_const_lt hpos |>.filter_mono nhdsWithin_le_nhds).and
        (((eventually_lt_nhds ht00).filter_mono nhdsWithin_le_nhds).and
          (((eventually_lt_nhds (by linarith : (0 : ℝ) < 1 - t₀)).filter_mono
            nhdsWithin_le_nhds).and self_mem_nhdsWithin)))
  obtain ⟨ε, f1, f2, f3, f4, hε⟩ := hev.exists
  obtain ⟨T, hT, hT0, hTneg⟩ := exists_crossing (F := Φ ε) (by rw [hΦ]; fun_prop) f3 f2 f1
  -- the curve
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ → V3, ν = fun t ↦ √(1 - ε - t) • u₁ + √ε • u₂ + √t • u₃ := ⟨_, rfl⟩
  have hin : ∀ᶠ t in 𝓝 T, 0 < 1 - ε - t ∧ 0 < t :=
    ((by fun_prop : Continuous fun t : ℝ ↦ 1 - ε - t).tendsto T |>.eventually_const_lt
      (by linarith [hT.2])).and (eventually_gt_nhds (hε.trans hT.1))
  have hcoord (t) (ht : 0 < 1 - ε - t ∧ 0 < t) : ⟪ν t, ν t⟫ = 1 ∧
      ⟪ν t, B.resp (ν t)⟫ = l₁ * (1 - ε - t) + l₂ * ε + l₃ * t ∧
      ⟪ν t, B.resp (ν t)⟫ ^ 2 - μ ^ 2 * ‖B.side (ν t)‖ ^ 2 = Φ ε t := by
    have g1 := sq_sqrt ht.1.le; have g2 := sq_sqrt hε.le; have g3 := sq_sqrt ht.2.le
    obtain ⟨e1, e2, e3⟩ := h.response_coords (n := ν t) (by rw [hν])
      (by rw [g1, g2, g3]; ring : √(1 - ε - t) ^ 2 + √ε ^ 2 + √t ^ 2 = 1)
    rw [g1, g2, g3, ← hl₁, ← hl₃] at e2 e3
    exact ⟨e1, e2, by rw [e2, e3, hΦ]⟩
  have hTin := hin.self_of_nhds
  obtain ⟨j1, j2, j3⟩ := hcoord T hTin
  have ha0 (t) (ht : 0 < 1 - ε - t ∧ 0 < t) : 0 < ⟪ν t, B.resp (ν t)⟫ := by
    rw [(hcoord t ht).2.1]
    have := mul_pos hm ht.1; have := mul_pos (hm.trans h12) hε; have := mul_pos h3 ht.2
    linarith
  have hkT : 0 < ‖B.side (ν T)‖ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    rw [h0, hT0] at j3
    have := ha0 T hTin
    simp at j3
    linarith
  -- continuity along the curve
  have cν : ContinuousAt ν T := by
    have : Continuous ν := by rw [hν]; fun_prop
    exact this.continuousAt
  have ca : ContinuousAt (fun t ↦ ⟪ν t, B.resp (ν t)⟫) T :=
    cν.inner (𝕜 := ℝ) (B.resp.continuous.continuousAt.comp cν)
  have cs : ContinuousAt (fun t ↦ B.side (ν t)) T :=
    (B.resp.continuous.continuousAt.comp cν).sub (ca.smul cν)
  have ck : ContinuousAt (fun t ↦ ‖B.side (ν t)‖) T := cs.norm
  have cu : ContinuousAt (fun t ↦ (‖B.side (ν t)‖)⁻¹ • B.side (ν t)) T :=
    (ck.inv₀ hkT.ne').smul cs
  have ce : ContinuousAt (fun t ↦ ν t ×₃ ((‖B.side (ν t)‖)⁻¹ • B.side (ν t))) T :=
    ((contDiff_cross (n := 0) (x := (ν T, (‖B.side (ν T)‖)⁻¹ • B.side (ν T))) contDiffAt_fst
      contDiffAt_snd).continuousAt).comp (f := fun t ↦ (ν t, (‖B.side (ν t)‖)⁻¹ • B.side (ν t)))
        (cν.prodMk cu)
  obtain ⟨u, hu⟩ : ∃ u : ℝ → V3, u = fun t ↦ (‖B.side (ν t)‖)⁻¹ • B.side (ν t) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ → V3, e = fun t ↦ ν t ×₃ u t := ⟨_, rfl⟩
  replace cu : ContinuousAt u T := by rw [hu]; exact cu
  replace ce : ContinuousAt e T := by rw [he, hu]; exact ce
  have frame (t) (ht : 0 < 1 - ε - t ∧ 0 < t) (hk : 0 < ‖B.side (ν t)‖) :
      B.side (ν t) = ‖B.side (ν t)‖ • u t ∧ ⟪u t, u t⟫ = 1 ∧ ⟪ν t, u t⟫ = 0 := by
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
    · dsimp only
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    · dsimp only; rw [real_inner_smul_right, inner_side (hcoord t ht).1, mul_zero]
  obtain ⟨fc, fu, fn⟩ := frame T hTin hkT
  have cσ : ContinuousAt (fun t ↦ ⟪B.resp (u t), e t⟫) T :=
    (B.resp.continuous.continuousAt.comp cu).inner (𝕜 := ℝ) ce
  have cD : ContinuousAt (fun t ↦ ⟪B.resp (u t), u t⟫ - ⟪B.resp (e t), e t⟫) T :=
    ((B.resp.continuous.continuousAt.comp cu).inner (𝕜 := ℝ) cu).sub
      ((B.resp.continuous.continuousAt.comp ce).inner (𝕜 := ℝ) ce)
  have hσ : ⟪B.resp (u T), e T⟫ ≠ 0 := by
    have g1 := sqrt_pos.2 hTin.1; have g2 := sqrt_pos.2 hε; have g3 := sqrt_pos.2 hTin.2
    have i1 : ⟪u₁, ν T⟫ = √(1 - ε - T) := by
      rw [hν]; simp only [inner_add_right, real_inner_smul_right, h.h11, h.h12, h.h13]; ring
    have i2 : ⟪u₂, ν T⟫ = √ε := by
      rw [hν]
      simp only [inner_add_right, real_inner_smul_right, h.h22, h.h23, real_inner_comm u₁ u₂, h.h12]
      ring
    have i3 : ⟪u₃, ν T⟫ = √T := by
      rw [hν]
      simp only [inner_add_right, real_inner_smul_right, h.h33, real_inner_comm u₂ u₃,
        real_inner_comm u₁ u₃, h.h13, h.h23]
      ring
    rw [he]
    exact coupling_ne h hl j1 (by rw [i1]; exact g1.ne') (by rw [i2]; exact g2.ne')
      (by rw [i3]; exact g3.ne') fc fu fn
  -- the ratio `q`
  have cq : ContinuousAt (fun t ↦ ⟪ν t, B.resp (ν t)⟫ / (μ * ‖B.side (ν t)‖)) T :=
    ca.div (continuousAt_const.mul ck) (mul_pos hμp hkT).ne'
  have hqT : ⟪ν T, B.resp (ν T)⟫ / (μ * ‖B.side (ν T)‖) = 1 := by
    rw [div_eq_one_iff_eq (mul_pos hμp hkT).ne', ← sq_eq_sq₀ (ha0 T hTin).le (by positivity), mul_pow]
    linarith
  have hkev : ∀ᶠ t in 𝓝 T, 0 < ‖B.side (ν t)‖ := ck.eventually_const_lt hkT
  have hq1 : ∀ᶠ t in 𝓝[>] T, ⟪ν t, B.resp (ν t)⟫ / (μ * ‖B.side (ν t)‖) < 1 := by
    filter_upwards [hTneg, hin.filter_mono nhdsWithin_le_nhds, hkev.filter_mono nhdsWithin_le_nhds]
      with t h1 h2 h4
    have h5 : 0 < μ * ‖B.side (ν t)‖ := by positivity
    rw [div_lt_one h5]
    refine abs_lt_of_sq_lt_sq' ?_ h5.le |>.2
    rw [mul_pow]
    linarith [(hcoord t h2).2.2]
  have hsign := eventually_turn_sign (l := 𝓝[>] T) (ck.tendsto.mono_left nhdsWithin_le_nhds)
    (cD.tendsto.mono_left nhdsWithin_le_nhds) (cσ.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := μ)) (by rw [← hqT]; exact cq.tendsto.mono_left nhdsWithin_le_nhds)
    hq1 hkT hμp hσ
  obtain ⟨t, ⟨-, ⟨β, b1, -, b3⟩, ⟨β', b4, -, b6⟩⟩, ht, hk⟩ :=
    (hsign.and ((hin.filter_mono nhdsWithin_le_nhds).and
      (hkev.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨kc, ku, kn⟩ := frame t ht hk
  have hn := (hcoord t ht).1
  have k1 : ⟪e t, e t⟫ = 1 := by rw [he]; dsimp only; rw [inner_cross_cross, hn, ku, kn]; ring
  have k2 : ⟪u t, e t⟫ = 0 := by rw [he]; exact inner_cross_self_right _ _
  have k3 : ⟪ν t, e t⟫ = 0 := by rw [he]; exact inner_cross_self_left _ _
  have hP : ⟪ν t, B.resp (ν t)⟫ =
      μ * (⟪ν t, B.resp (ν t)⟫ / (μ * ‖B.side (ν t)‖) * ‖B.side (ν t)‖) := by field_simp
  obtain ⟨p1, p2, p3, p4⟩ := singular_state hn kc ku k1 k2 kn k3 b1 hP
  obtain ⟨p5, p6, p7, p8⟩ := singular_state hn kc ku k1 k2 kn k3 b4 hP
  refine ⟨ν t, hn, ?_, ⟨_, p1, p2, p3, by rw [p4]; exact mul_pos hμp b3⟩,
    ⟨_, p5, p6, p7, by rw [p8]; exact mul_neg_of_pos_of_neg hμp b6⟩⟩
  rw [hν]
  dsimp only
  rw [h.inner_d]
  exact mul_pos (sqrt_pos.2 ht.1) h.side

/-- **For every rigid body and every `μ > μMin` the contact force can turn the sliding direction
towards the paradox.** The centre of mass is above `P`. -/
theorem exists_attracting (hμ : B.μMin < μ) : ∃ n v, ⟪n, n⟫ = 1 ∧ 0 < ⟪n, B.d⟫ ∧ ⟪n, v⟫ = 0 ∧
    v ≠ 0 ∧ B.slipCoeff μ n v = 0 ∧ 0 < B.turnRate μ n v := by
  obtain ⟨u₁, u₂, u₃, l₂, h⟩ := B.exists_axes
  rcases h.le.lt_or_eq with hl | hl
  · obtain ⟨n, h1, h2, ⟨v, h3, h4, h5, h6⟩, -⟩ := exists_both_of_lt hμ h hl
    exact ⟨n, v, h1, h2, h3, h4, h5, h6⟩
  · exact exists_attracting_of_large hμ h (by linarith [B.lt_norm_resp])

theorem slipLoad_zero (g : ℝ) (n : V3) (hn : ⟪n, n⟫ = 1) : B.slipLoad g n 0 = -g := by
  have h0 (a : V3) : (0 : V3) ×₃ a = 0 := by simp [cross]
  rw [slipLoad, freeAccel, freeSpin, h0, h0, map_zero, neg_zero, h0, sub_zero, sub_zero,
    inner_neg_right, real_inner_smul_right, hn, mul_one]

/-- **The critical friction coefficient of every rigid body in space is `μMin`.** For `μ > μMin` there
is a singular state `(n, 0, v)` such that from all states close to it with unit normal, horizontal
velocity and `slipCoeff > 0` a slip motion starts whose normal force tends to infinity in finite time.
Such states exist in every neighbourhood. -/
theorem exists_diverging (hg : 0 < g) (hμ : B.μMin < μ) :
    ∃ n v : V3, ⟪n, n⟫ = 1 ∧ 0 < ⟪n, B.d⟫ ∧ ⟪n, v⟫ = 0 ∧ ∃ V ∈ 𝓝 ((n, (0 : V3)), v),
      (∀ x ∈ V, ⟪x.1.1, x.1.1⟫ = 1 → ⟪x.1.1, x.2⟫ = 0 → 0 < B.slipCoeff μ x.1.1 x.2 →
        ∃ (n' ω' v' : ℝ → V3) (N : ℝ → ℝ) (T : ℝ), 0 < T ∧ B.SlipMotion g μ n' ω' v' N 0 T ∧
          Tendsto (fun t ↦ ((n' t, ω' t), v' t)) (𝓝[>] 0) (𝓝 x) ∧ Tendsto N (𝓝[<] T) atTop) ∧
      ∃ᶠ x in 𝓝 ((n, (0 : V3)), v), ⟪x.1.1, x.1.1⟫ = 1 ∧ ⟪x.1.1, x.2⟫ = 0 ∧
        0 < B.slipCoeff μ x.1.1 x.2 := by
  obtain ⟨n, v, h1, h2, h3, h4, h5, h6⟩ := exists_attracting hμ
  have hb : B.slipLoad g n 0 < 0 := by rw [slipLoad_zero g n h1]; linarith
  obtain ⟨V, hV, key⟩ := exists_diverging_slipMotion h4 h5 hb h6 one_pos
  refine ⟨n, v, h1, h2, h3, V, hV, fun x hx x1 x2 x3 ↦ ?_, frequently_start h1 h3 h4 h5 h6 0⟩
  obtain ⟨n', ω', v', N, T, y, hT, -, k1, k2, -, -, -, -, -, k3, -⟩ := key x hx x1 x2 x3
  exact ⟨n', ω', v', N, T, hT, k1, k2, k3⟩

end RigidBody

end LeanPainleve
