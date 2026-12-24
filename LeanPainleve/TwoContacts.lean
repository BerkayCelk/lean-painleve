import LeanPainleve.Threshold

/-!
# Two contacts

With two sliding contacts the normal accelerations are `a = P N + b` with a `2 × 2` matrix `P`. If
each contact alone is free of the paradox, `0 < p₁₁` and `0 < p₂₂`, the two contacts together can
still be inconsistent. This happens for some load `b` if and only if both couplings `p₁₂`, `p₂₁` are
negative and `det P ≤ 0`.

A rigid body with two contacts on one flat floor always has `0 < det P`, so there the second contact
adds no paradox. A ladder that slides on the floor and along a wall has the paradox, also at friction
coefficients for which the lower contact alone is harmless.
-/

namespace LeanPainleve

open Real Set

/-- Consistent normal forces `(x, y)` and normal accelerations at two sliding contacts. -/
structure ContactPair (p₁₁ p₁₂ p₂₁ p₂₂ b₁ b₂ x y : ℝ) : Prop where
  x_nonneg : 0 ≤ x
  y_nonneg : 0 ≤ y
  first_nonneg : 0 ≤ p₁₁ * x + p₁₂ * y + b₁
  second_nonneg : 0 ≤ p₂₁ * x + p₂₂ * y + b₂
  first_compl : x * (p₁₁ * x + p₁₂ * y + b₁) = 0
  second_compl : y * (p₂₁ * x + p₂₂ * y + b₂) = 0

variable {p₁₁ p₁₂ p₂₁ p₂₂ b₁ b₂ x y : ℝ}

theorem ContactPair.swap (h : ContactPair p₁₁ p₁₂ p₂₁ p₂₂ b₁ b₂ x y) :
    ContactPair p₂₂ p₂₁ p₁₂ p₁₁ b₂ b₁ y x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> first | assumption | (rw [add_comm (_ * y)]; assumption)

/-- Intermediate value argument: solve the first contact for given force `y` at the second. -/
theorem exists_contactPair_of_large (h₁ : 0 < p₁₁) {Y : ℝ} (hY : 0 ≤ Y)
    (h : 0 ≤ p₂₁ * max 0 ((-b₁ - p₁₂ * Y) / p₁₁) + p₂₂ * Y + b₂) :
    ∃ x y, ContactPair p₁₁ p₁₂ p₂₁ p₂₂ b₁ b₂ x y := by
  have key (y : ℝ) : 0 ≤ p₁₁ * max 0 ((-b₁ - p₁₂ * y) / p₁₁) + p₁₂ * y + b₁ ∧
      max 0 ((-b₁ - p₁₂ * y) / p₁₁) *
        (p₁₁ * max 0 ((-b₁ - p₁₂ * y) / p₁₁) + p₁₂ * y + b₁) = 0 := by
    rcases le_total ((-b₁ - p₁₂ * y) / p₁₁) 0 with h0 | h0
    · rw [max_eq_left h0]
      rw [div_le_iff₀ h₁] at h0
      exact ⟨by linarith, by ring⟩
    · rw [max_eq_right h0]
      have h1 : p₁₁ * ((-b₁ - p₁₂ * y) / p₁₁) + p₁₂ * y + b₁ = 0 := by field_simp; ring
      rw [h1]
      exact ⟨le_rfl, mul_zero _⟩
  rcases le_or_gt 0 (p₂₁ * max 0 ((-b₁ - p₁₂ * 0) / p₁₁) + p₂₂ * 0 + b₂) with h0 | h0
  · exact ⟨_, 0, le_max_left _ _, le_rfl, (key 0).1, h0, (key 0).2, zero_mul _⟩
  · have hc : Continuous fun y ↦ p₂₁ * max 0 ((-b₁ - p₁₂ * y) / p₁₁) + p₂₂ * y + b₂ := by
      fun_prop
    obtain ⟨y, hy, h1⟩ := intermediate_value_Icc hY hc.continuousOn ⟨h0.le, h⟩
    dsimp only at h1
    exact ⟨_, y, le_max_left _ _, hy.1, (key y).1, h1.ge, (key y).2, by rw [h1, mul_zero]⟩

/-- With a nonnegative coupling a consistent contact exists for every load. -/
theorem exists_contactPair_of_nonneg (h₁ : 0 < p₁₁) (h₂ : 0 < p₂₂) (h : 0 ≤ p₁₂) (b₁ b₂ : ℝ) :
    ∃ x y, ContactPair p₁₁ p₁₂ p₂₁ p₂₂ b₁ b₂ x y := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (|p₂₁| * (|b₁| / p₁₁) + |b₂|) / p₂₂ := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  refine exists_contactPair_of_large h₁ hY0 ?_
  have h3 : max 0 ((-b₁ - p₁₂ * Y) / p₁₁) ≤ |b₁| / p₁₁ := by
    refine max_le (by positivity) ?_
    gcongr
    linarith [neg_abs_le b₁, mul_nonneg h hY0]
  have h4 : -(|p₂₁| * (|b₁| / p₁₁)) ≤ p₂₁ * max 0 ((-b₁ - p₁₂ * Y) / p₁₁) := by
    have h5 : |p₂₁ * max 0 ((-b₁ - p₁₂ * Y) / p₁₁)| ≤ |p₂₁| * (|b₁| / p₁₁) := by
      rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]; gcongr
    linarith [neg_abs_le (p₂₁ * max 0 ((-b₁ - p₁₂ * Y) / p₁₁))]
  have h5 : p₂₂ * Y = |p₂₁| * (|b₁| / p₁₁) + |b₂| := by rw [hY]; field_simp
  linarith [neg_abs_le b₂]

theorem exists_contactPair_of_det (h₁ : 0 < p₁₁) (h3 : p₁₂ < 0) (h4 : p₂₁ < 0)
    (h : 0 < p₁₁ * p₂₂ - p₁₂ * p₂₁) (b₁ b₂ : ℝ) :
    ∃ x y, ContactPair p₁₁ p₁₂ p₂₁ p₂₂ b₁ b₂ x y := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (-p₂₁ * |b₁| + p₁₁ * |b₂|) / (p₁₁ * p₂₂ - p₁₂ * p₂₁) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity)) h.le
  refine exists_contactPair_of_large h₁ hY0 ?_
  have h5 : max 0 ((-b₁ - p₁₂ * Y) / p₁₁) ≤ (|b₁| - p₁₂ * Y) / p₁₁ := by
    refine max_le (div_nonneg ?_ h₁.le) ?_
    · linarith [abs_nonneg b₁, mul_nonneg (neg_nonneg.2 h3.le) hY0]
    · gcongr
      exact neg_le_abs b₁
  have h6 := mul_le_mul_of_nonpos_left h5 h4.le
  have h7 : p₂₁ * ((|b₁| - p₁₂ * Y) / p₁₁) + p₂₂ * Y = |b₂| := by
    have h8 : (p₁₁ * p₂₂ - p₁₂ * p₂₁) * Y = -p₂₁ * |b₁| + p₁₁ * |b₂| := by
      rw [hY]; field_simp
    field_simp
    linarith
  linarith [neg_abs_le b₂]

/-- **The paradox of two contacts.** -/
theorem forall_exists_contactPair_iff (h₁ : 0 < p₁₁) (h₂ : 0 < p₂₂) :
    (∀ b₁ b₂, ∃ x y, ContactPair p₁₁ p₁₂ p₂₁ p₂₂ b₁ b₂ x y) ↔
      0 ≤ p₁₂ ∨ 0 ≤ p₂₁ ∨ 0 < p₁₁ * p₂₂ - p₁₂ * p₂₁ := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨h3, h4, h5⟩ := hc
    obtain ⟨x, y, h⟩ := h (-1) (-1)
    have h6 := h.first_nonneg
    have h7 := h.second_nonneg
    -- eliminate `x`
    have h8 := mul_nonneg h₂.le h6
    have h9 := mul_nonneg (neg_nonneg.2 h3.le) h7
    have h10 := mul_nonneg (neg_nonneg.2 h5) h.x_nonneg
    linarith
  · intro h b₁ b₂
    rcases le_or_gt 0 p₁₂ with h3 | h3
    · exact exists_contactPair_of_nonneg h₁ h₂ h3 b₁ b₂
    rcases le_or_gt 0 p₂₁ with h4 | h4
    · obtain ⟨x, y, h⟩ := exists_contactPair_of_nonneg (p₂₁ := p₁₂) h₂ h₁ h4 b₂ b₁
      exact ⟨y, x, h.swap⟩
    exact exists_contactPair_of_det h₁ h3 h4
      ((h.resolve_left h3.not_ge).resolve_left h4.not_ge) b₁ b₂

/-- If all principal minors are positive, the contact forces are unique. -/
theorem ContactPair.unique (h₁ : 0 < p₁₁) (h₂ : 0 < p₂₂) (hd : 0 < p₁₁ * p₂₂ - p₁₂ * p₂₁)
    {x' y' : ℝ} (h : ContactPair p₁₁ p₁₂ p₂₁ p₂₂ b₁ b₂ x y)
    (h' : ContactPair p₁₁ p₁₂ p₂₁ p₂₂ b₁ b₂ x' y') : x = x' ∧ y = y' := by
  have e1 : (x - x') * (p₁₁ * (x - x') + p₁₂ * (y - y')) ≤ 0 := by
    linarith [mul_nonneg h.x_nonneg h'.first_nonneg, mul_nonneg h'.x_nonneg h.first_nonneg,
      h.first_compl, h'.first_compl]
  have e2 : (y - y') * (p₂₁ * (x - x') + p₂₂ * (y - y')) ≤ 0 := by
    linarith [mul_nonneg h.y_nonneg h'.second_nonneg, mul_nonneg h'.y_nonneg h.second_nonneg,
      h.second_compl, h'.second_compl]
  obtain ⟨s, hs⟩ : ∃ s, s = x - x' := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = y - y' := ⟨_, rfl⟩
  rw [← hs, ← ht] at e1 e2
  have hst : s = 0 ∧ t = 0 := by
    by_cases h0 : s * t = 0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · refine ⟨h0, ?_⟩
        rw [h0] at e2
        by_contra ht0
        have := mul_pos h₂ (sq_pos_of_ne_zero ht0)
        linarith
      · refine ⟨?_, h0⟩
        rw [h0] at e1
        by_contra hs0
        have := mul_pos h₁ (sq_pos_of_ne_zero hs0)
        linarith
    · exfalso
      have h3 : p₁₁ * s ^ 2 ≤ -(p₁₂ * (s * t)) := by linarith
      have h4 : p₂₂ * t ^ 2 ≤ -(p₂₁ * (s * t)) := by linarith
      have h5 := mul_le_mul h3 h4 (by positivity) ((by positivity : 0 ≤ p₁₁ * s ^ 2).trans h3)
      have h6 := mul_pos hd (sq_pos_of_ne_zero h0)
      linarith
  exact ⟨by linarith [hst.1], by linarith [hst.2]⟩

/-! ### A rigid body on one flat floor -/

/-- Response matrix of a rigid body of mass `m` and moment of inertia `J` that slides on a flat floor.
The contacts have the horizontal positions `x₁`, `x₂` relative to the centre of mass, which has the
height `h` above the floor. Entry for the acceleration at `x` and the force at `x'`. -/
noncomputable def floorResponse (m J μ h x x' : ℝ) : ℝ := 1 / m + x * (x' - μ * h) / J

theorem floorResponse_det {m J : ℝ} (hm : 0 < m) (hJ : 0 < J) (μ h x₁ x₂ : ℝ) :
    floorResponse m J μ h x₁ x₁ * floorResponse m J μ h x₂ x₂ -
      floorResponse m J μ h x₁ x₂ * floorResponse m J μ h x₂ x₁ = (x₁ - x₂) ^ 2 / (m * J) := by
  simp only [floorResponse]
  field_simp
  ring

/-- **On a flat floor the second contact adds no paradox.** -/
theorem exists_unique_floor_contact {m J μ h x₁ x₂ : ℝ} (hm : 0 < m) (hJ : 0 < J) (hx : x₁ ≠ x₂)
    (h₁ : 0 < floorResponse m J μ h x₁ x₁) (h₂ : 0 < floorResponse m J μ h x₂ x₂) (b₁ b₂ : ℝ) :
    ∃! N : ℝ × ℝ, ContactPair (floorResponse m J μ h x₁ x₁) (floorResponse m J μ h x₁ x₂)
      (floorResponse m J μ h x₂ x₁) (floorResponse m J μ h x₂ x₂) b₁ b₂ N.1 N.2 := by
  have hd : 0 < floorResponse m J μ h x₁ x₁ * floorResponse m J μ h x₂ x₂ -
      floorResponse m J μ h x₁ x₂ * floorResponse m J μ h x₂ x₁ := by
    rw [floorResponse_det hm hJ]
    have := sub_ne_zero.2 hx
    positivity
  obtain ⟨x, y, h⟩ := (forall_exists_contactPair_iff h₁ h₂).2 (.inr (.inr hd)) b₁ b₂
  exact ⟨(x, y), h, fun N hN ↦ Prod.ext (hN.unique h₁ h₂ hd h).1 (hN.unique h₁ h₂ hd h).2⟩

/-! ### A ladder against a wall -/

/-- A ladder at angle `θ` to the floor leans against a wall and slides down. `l` is the distance of
the centre of mass from each end, `r` the radius of gyration. The floor exerts the normal force `N₁`
and the friction `μ₁ N₁` towards the wall, the wall the normal force `N₂` and the friction `μ₂ N₂`
upwards. `a₁` and `a₂` are the accelerations of the ends away from the floor and from the wall. -/
structure LadderDynamics (m r l g μ₁ μ₂ θ ω α ax ay a₁ a₂ N₁ N₂ : ℝ) : Prop where
  newton_x : m * ax = N₂ - μ₁ * N₁
  newton_y : m * ay = N₁ + μ₂ * N₂ - m * g
  euler : m * r ^ 2 * α = l * (sin θ + μ₂ * cos θ) * N₂ - l * (cos θ - μ₁ * sin θ) * N₁
  floor : a₁ = ay - l * (cos θ * α - sin θ * ω ^ 2)
  wall : a₂ = ax + l * (sin θ * α + cos θ * ω ^ 2)

/-- Consistent contact of the ladder: neither surface pulls, the ends do not accelerate into them, and
each normal force acts only without acceleration away from its surface. -/
structure LadderContact (m r l g μ₁ μ₂ θ ω α ax ay a₁ a₂ N₁ N₂ : ℝ) : Prop extends
    LadderDynamics m r l g μ₁ μ₂ θ ω α ax ay a₁ a₂ N₁ N₂ where
  floor_force : 0 ≤ N₁
  wall_force : 0 ≤ N₂
  floor_accel : 0 ≤ a₁
  wall_accel : 0 ≤ a₂
  floor_compl : N₁ * a₁ = 0
  wall_compl : N₂ * a₂ = 0

variable {m r l g μ₁ μ₂ θ ω : ℝ}

/-- The contact problem of the ladder, multiplied by `m`. -/
theorem exists_ladderContact_iff (hm : 0 < m) (hr : 0 < r) :
    (∃ α ax ay a₁ a₂ N₁ N₂, LadderContact m r l g μ₁ μ₂ θ ω α ax ay a₁ a₂ N₁ N₂) ↔
      ∃ N₁ N₂, ContactPair (1 + l ^ 2 / r ^ 2 * cos θ * (cos θ - μ₁ * sin θ))
        (μ₂ - l ^ 2 / r ^ 2 * cos θ * (sin θ + μ₂ * cos θ))
        (-μ₁ - l ^ 2 / r ^ 2 * sin θ * (cos θ - μ₁ * sin θ))
        (1 + l ^ 2 / r ^ 2 * sin θ * (sin θ + μ₂ * cos θ))
        (m * (-g + l * sin θ * ω ^ 2)) (m * (l * cos θ * ω ^ 2)) N₁ N₂ := by
  constructor
  · rintro ⟨α, ax, ay, a₁, a₂, N₁, N₂, h⟩
    have hα : α = (l * (sin θ + μ₂ * cos θ) * N₂ - l * (cos θ - μ₁ * sin θ) * N₁) / (m * r ^ 2) := by
      rw [eq_div_iff (by positivity), ← h.euler]; ring
    have e1 : (1 + l ^ 2 / r ^ 2 * cos θ * (cos θ - μ₁ * sin θ)) * N₁ +
        (μ₂ - l ^ 2 / r ^ 2 * cos θ * (sin θ + μ₂ * cos θ)) * N₂ +
          m * (-g + l * sin θ * ω ^ 2) = m * a₁ := by
      have e3 : m * a₁ = m * ay - m * (l * (cos θ * α - sin θ * ω ^ 2)) := by rw [h.floor]; ring
      rw [e3, h.newton_y, hα]; field_simp; ring
    have e2 : (-μ₁ - l ^ 2 / r ^ 2 * sin θ * (cos θ - μ₁ * sin θ)) * N₁ +
        (1 + l ^ 2 / r ^ 2 * sin θ * (sin θ + μ₂ * cos θ)) * N₂ +
          m * (l * cos θ * ω ^ 2) = m * a₂ := by
      have e3 : m * a₂ = m * ax + m * (l * (sin θ * α + cos θ * ω ^ 2)) := by rw [h.wall]; ring
      rw [e3, h.newton_x, hα]; field_simp; ring
    refine ⟨N₁, N₂, h.floor_force, h.wall_force, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact mul_nonneg hm.le h.floor_accel
    · rw [e2]; exact mul_nonneg hm.le h.wall_accel
    · rw [e1]; linear_combination m * h.floor_compl
    · rw [e2]; linear_combination m * h.wall_compl
  · rintro ⟨N₁, N₂, h⟩
    obtain ⟨α, hα⟩ : ∃ α, α =
      (l * (sin θ + μ₂ * cos θ) * N₂ - l * (cos θ - μ₁ * sin θ) * N₁) / (m * r ^ 2) := ⟨_, rfl⟩
    have e1 : (N₁ + μ₂ * N₂ - m * g) / m - l * (cos θ * α - sin θ * ω ^ 2) =
        ((1 + l ^ 2 / r ^ 2 * cos θ * (cos θ - μ₁ * sin θ)) * N₁ +
        (μ₂ - l ^ 2 / r ^ 2 * cos θ * (sin θ + μ₂ * cos θ)) * N₂ +
          m * (-g + l * sin θ * ω ^ 2)) / m := by
      rw [hα]; field_simp; ring
    have e2 : (N₂ - μ₁ * N₁) / m + l * (sin θ * α + cos θ * ω ^ 2) =
        ((-μ₁ - l ^ 2 / r ^ 2 * sin θ * (cos θ - μ₁ * sin θ)) * N₁ +
        (1 + l ^ 2 / r ^ 2 * sin θ * (sin θ + μ₂ * cos θ)) * N₂ +
          m * (l * cos θ * ω ^ 2)) / m := by
      rw [hα]; field_simp; ring
    refine ⟨α, (N₂ - μ₁ * N₁) / m, (N₁ + μ₂ * N₂ - m * g) / m, _, _, N₁, N₂,
      ⟨by field_simp, by field_simp, by rw [hα]; field_simp, rfl, rfl⟩, h.x_nonneg, h.y_nonneg,
      ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact div_nonneg h.first_nonneg hm.le
    · rw [e2]; exact div_nonneg h.second_nonneg hm.le
    · rw [e1, ← mul_div_assoc, h.first_compl, zero_div]
    · rw [e2, ← mul_div_assoc, h.second_compl, zero_div]

/-- **Paradox of the ladder.** Let the wall be smooth, and let the floor friction satisfy
`1 + r² / l² ≤ μ₁ sin (2 θ)`, but `μ₁ < μP r l θ`, so that the lower contact alone has no paradox. Then
the ladder has no consistent contact if it slides slowly. -/
theorem ladder_paradox (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hg : 0 < g) (h₀ : 0 < θ)
    (h₁ : θ < π / 2) (hμ : 1 + r ^ 2 / l ^ 2 ≤ μ₁ * sin (2 * θ)) (hμ' : μ₁ < μP r l θ) :
    ∃ ω₀ > 0, ∀ ω, |ω| < ω₀ → ¬ ∃ α ax ay a₁ a₂ N₁ N₂,
      LadderContact m r l g μ₁ 0 θ ω α ax ay a₁ a₂ N₁ N₂ := by
  have hs := sin_pos_of_acute h₀ h₁
  have hc := cos_pos_of_acute h₀ h₁
  have hsc := sin_sq_add_cos_sq θ
  obtain ⟨k, hk⟩ : ∃ k, k = l ^ 2 / r ^ 2 := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have h3 : 1 + k ≤ k * (2 * μ₁ * sin θ * cos θ) := by
    have h4 : k * (1 + r ^ 2 / l ^ 2) = 1 + k := by rw [hk]; field_simp; ring
    rw [← h4]
    rw [sin_two_mul] at hμ
    have := mul_le_mul_of_nonneg_left hμ hk0.le
    linarith
  obtain ⟨p₁₁, hp11⟩ : ∃ p, p = 1 + k * cos θ * (cos θ - μ₁ * sin θ) := ⟨_, rfl⟩
  obtain ⟨p₁₂, hp12⟩ : ∃ p, p = 0 - k * cos θ * (sin θ + 0 * cos θ) := ⟨_, rfl⟩
  obtain ⟨p₂₁, hp21⟩ : ∃ p, p = -μ₁ - k * sin θ * (cos θ - μ₁ * sin θ) := ⟨_, rfl⟩
  obtain ⟨p₂₂, hp22⟩ : ∃ p, p = 1 + k * sin θ * (sin θ + 0 * cos θ) := ⟨_, rfl⟩
  have q11 : 0 < p₁₁ := by
    rw [μP, lt_div_iff₀ (by positivity)] at hμ'
    have h4 : p₁₁ = (r ^ 2 + l ^ 2 * cos θ ^ 2 - μ₁ * (l ^ 2 * (sin θ * cos θ))) / r ^ 2 := by
      rw [hp11, hk]; field_simp; ring
    rw [h4]
    exact div_pos (by linarith) (by positivity)
  have q12 : p₁₂ < 0 := by
    have : 0 < k * cos θ * sin θ := by positivity
    rw [hp12]; linarith
  have q22 : 0 < p₂₂ := by
    have : 0 < k * sin θ * sin θ := by positivity
    rw [hp22]; linarith
  have qd : p₁₁ * p₂₂ - p₁₂ * p₂₁ ≤ 0 := by
    have h4 : p₁₁ * p₂₂ - p₁₂ * p₂₁ = 1 + k - k * (2 * μ₁ * sin θ * cos θ) := by
      rw [hp11, hp12, hp21, hp22]; linear_combination k * hsc
    linarith
  have q21 : p₂₁ < 0 := by
    by_contra! h4
    have := mul_pos q11 q22
    have := mul_nonneg (neg_nonneg.2 q12.le) h4
    linarith
  -- small angular velocity
  have hlim : ∀ᶠ ω in nhds (0 : ℝ), p₁₁ * (l * cos θ * ω ^ 2) < p₂₁ * (-g + l * sin θ * ω ^ 2) := by
    have h5 : Continuous fun ω : ℝ ↦ p₂₁ * (-g + l * sin θ * ω ^ 2) - p₁₁ * (l * cos θ * ω ^ 2) := by
      fun_prop
    have h6 : 0 < p₂₁ * (-g + l * sin θ * (0 : ℝ) ^ 2) - p₁₁ * (l * cos θ * (0 : ℝ) ^ 2) := by
      nlinarith
    filter_upwards [h5.continuousAt.eventually_const_lt h6] with ω hω
    linarith
  obtain ⟨ω₀, hω₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hlim
  refine ⟨ω₀, hω₀, fun ω hω ↦ ?_⟩
  have h5 := hball ω (by simpa using hω)
  rw [exists_ladderContact_iff hm hr, ← hk, ← hp11, ← hp12, ← hp21, ← hp22]
  rintro ⟨x, y, h⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b, b = m * (-g + l * sin θ * ω ^ 2) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, b = m * (l * cos θ * ω ^ 2) := ⟨_, rfl⟩
  rw [← hb₁, ← hb₂] at h
  have hb2 : 0 ≤ b₂ := by rw [hb₂]; positivity
  have h6 : p₁₁ * b₂ < p₂₁ * b₁ := by
    rw [hb₁, hb₂]
    have := mul_lt_mul_of_pos_left h5 hm
    linarith
  have hb1 : b₁ < 0 := by
    by_contra! h7
    have := mul_nonneg q11.le hb2
    have := mul_nonneg (neg_nonneg.2 q21.le) h7
    linarith
  have hx : 0 < x := by
    by_contra! h7
    have h8 : x = 0 := le_antisymm h7 h.x_nonneg
    have h9 := h.first_nonneg
    rw [h8] at h9
    have := mul_nonneg (neg_nonneg.2 q12.le) h.y_nonneg
    linarith
  have h7 := (mul_eq_zero.1 h.first_compl).resolve_left hx.ne'
  -- eliminate `x`
  have h8 := mul_nonneg q11.le h.second_nonneg
  have h9 : p₁₁ * (p₂₁ * x + p₂₂ * y + b₂) =
      (p₁₁ * p₂₂ - p₁₂ * p₂₁) * y + (p₁₁ * b₂ - p₂₁ * b₁) := by
    linear_combination p₂₁ * h7
  have h10 := mul_nonneg (neg_nonneg.2 qd) h.y_nonneg
  linarith

/-- A uniform ladder at `45°` with smooth wall: the paradox appears already for `4 / 3 ≤ μ₁`, for the
lower contact alone only above `5 / 3`. -/
theorem uniform_ladder_paradox (hm : 0 < m) (hl : 0 < l) (hg : 0 < g) (h : 4 / 3 ≤ μ₁)
    (h' : μ₁ < 5 / 3) : ∃ ω₀ > 0, ∀ ω, |ω| < ω₀ → ¬ ∃ α ax ay a₁ a₂ N₁ N₂,
      LadderContact m (l / √3) l g μ₁ 0 (π / 4) ω α ax ay a₁ a₂ N₁ N₂ := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  refine ladder_paradox hm (by positivity) hl hg (by positivity) (by linarith [pi_pos]) ?_ ?_
  · rw [show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two, div_pow, h3]
    field_simp
    linarith
  · have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    rw [μP, sin_pi_div_four, cos_pi_div_four, div_pow, h3]
    refine h'.trans_le (le_of_eq ?_)
    have h4 : √2 / 2 * (√2 / 2) = 1 / 2 := by linarith
    have h5 : (√2 / 2) ^ 2 = 1 / 2 := by linarith
    rw [h4, h5]
    field_simp
    norm_num

end LeanPainleve
