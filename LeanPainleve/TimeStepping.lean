import LeanPainleve.Impulse

/-!
# Time stepping for the body

The scheme moves the body with constant velocities during a step of length `h`. If the contact point is then on
or below the floor, an impulse acts that satisfies the laws of an inelastic impact with Coulomb friction.
Such an impulse always exists, also in the paradox. This file contains the estimates that do not depend on
`h`.

The main one is `Steps.friction_right`: if the contact point slides to the right at the end of a short interval
of time, then every impulse in this interval had full friction to the left. The reason is that the
response of the body to impulses is positive definite.
-/

namespace LeanPainleve

open Real Set Finset

/-- A sequence of time steps of length `h`. The step from `i` to `i + 1` has the impulses `N i` and
`F i`. -/
structure Steps (m r l g μ h : ℝ) (Y θ U V ω N F : ℕ → ℝ) : Prop where
  height : ∀ i, Y (i + 1) = Y i + h * V i
  angle : ∀ i, θ (i + 1) = θ i + h * ω i
  horizontal : ∀ i, m * (U (i + 1) - U i) = F i
  vertical : ∀ i, m * (V (i + 1) - V i) = N i - m * g * h
  moment : ∀ i, m * r ^ 2 * (ω (i + 1) - ω i) =
    l * (F i * sin (θ (i + 1)) - N i * cos (θ (i + 1)))
  nonneg : ∀ i, 0 ≤ N i
  cone : ∀ i, |F i| ≤ μ * N i
  /-- No impulse above the floor. -/
  free : ∀ i, l * sin (θ (i + 1)) < Y (i + 1) → N i = 0
  /-- On or below the floor the contact point does not move downwards after the step. -/
  velocity : ∀ i, Y (i + 1) ≤ l * sin (θ (i + 1)) →
    0 ≤ V (i + 1) - l * cos (θ (i + 1)) * ω (i + 1)
  complementarity : ∀ i, N i ≠ 0 → V (i + 1) - l * cos (θ (i + 1)) * ω (i + 1) = 0
  slides_right : ∀ i, 0 < U (i + 1) + l * sin (θ (i + 1)) * ω (i + 1) → F i = -(μ * N i)
  slides_left : ∀ i, U (i + 1) + l * sin (θ (i + 1)) * ω (i + 1) < 0 → F i = μ * N i

variable {m r l g μ h : ℝ}

/-- The scheme can always be continued. -/
theorem exists_steps (hm : 0 < m) (hr : 0 < r) (hμ : 0 ≤ μ) (l g h Y₀ θ₀ U₀ V₀ ω₀ : ℝ) :
    ∃ Y θ U V ω N F : ℕ → ℝ, Steps m r l g μ h Y θ U V ω N F ∧
      Y 0 = Y₀ ∧ θ 0 = θ₀ ∧ U 0 = U₀ ∧ V 0 = V₀ ∧ ω 0 = ω₀ := by
  -- one step from the state `(Y, θ, U, V, ω)`
  have one (s : ℝ × ℝ × ℝ × ℝ × ℝ) : ∃ p : (ℝ × ℝ × ℝ) × ℝ × ℝ,
      m * (p.1.1 - s.2.2.1) = p.2.2 ∧ m * (p.1.2.1 - s.2.2.2.1) = p.2.1 - m * g * h ∧
      m * r ^ 2 * (p.1.2.2 - s.2.2.2.2) = l * (p.2.2 * sin (s.2.1 + h * s.2.2.2.2) -
        p.2.1 * cos (s.2.1 + h * s.2.2.2.2)) ∧ 0 ≤ p.2.1 ∧ |p.2.2| ≤ μ * p.2.1 ∧
      (l * sin (s.2.1 + h * s.2.2.2.2) < s.1 + h * s.2.2.2.1 → p.2.1 = 0) ∧
      (s.1 + h * s.2.2.2.1 ≤ l * sin (s.2.1 + h * s.2.2.2.2) →
        0 ≤ p.1.2.1 - l * cos (s.2.1 + h * s.2.2.2.2) * p.1.2.2) ∧
      (p.2.1 ≠ 0 → p.1.2.1 - l * cos (s.2.1 + h * s.2.2.2.2) * p.1.2.2 = 0) ∧
      (0 < p.1.1 + l * sin (s.2.1 + h * s.2.2.2.2) * p.1.2.2 → p.2.2 = -(μ * p.2.1)) ∧
      (p.1.1 + l * sin (s.2.1 + h * s.2.2.2.2) * p.1.2.2 < 0 → p.2.2 = μ * p.2.1) := by
    obtain ⟨Y, θ, U, V, ω⟩ := s
    dsimp only
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = θ + h * ω := ⟨_, rfl⟩
    rw [← hφ]
    rcases lt_or_ge (l * sin φ) (Y + h * V) with hY | hY
    · refine ⟨((U, V - g * h, ω), 0, 0), ?_⟩
      dsimp only
      refine ⟨by ring, by ring, by ring, le_rfl, by simp, fun _ ↦ rfl, fun h' ↦ absurd hY h'.not_gt,
        fun h' ↦ absurd rfl h', fun _ ↦ by simp, fun _ ↦ by simp⟩
    · obtain ⟨Λt, Λn, ω', u', v', H⟩ := exists_impulseStep hm hr hμ l g φ ω (U + l * sin φ * ω)
        (V - g * h - l * cos φ * ω) 0
      have h1 := H.newton_x; have h2 := H.newton_y; have h3 := H.euler
      have e1 : u' - l * sin φ * ω' + l * sin φ * ω' = u' := by ring
      have e2 : v' + l * cos φ * ω' - l * cos φ * ω' = v' := by ring
      refine ⟨((u' - l * sin φ * ω', v' + l * cos φ * ω', ω'), Λn, Λt), ?_⟩
      dsimp only
      rw [e1, e2]
      refine ⟨by linarith, by linarith, by linarith, H.impulse_nonneg, H.cone,
        fun h' ↦ absurd hY h'.not_ge, fun _ ↦ H.velocity_nonneg, fun h' ↦ ?_, ?_, ?_⟩
      · exact (mul_eq_zero.1 H.complementarity).resolve_left h'
      · exact H.slides_right
      · exact H.slides_left
  choose p hp using one
  let S : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ := fun i ↦ Nat.rec (Y₀, θ₀, U₀, V₀, ω₀)
    (fun _ s ↦ (s.1 + h * s.2.2.2.1, s.2.1 + h * s.2.2.2.2, (p s).1)) i
  refine ⟨fun i ↦ (S i).1, fun i ↦ (S i).2.1, fun i ↦ (S i).2.2.1, fun i ↦ (S i).2.2.2.1,
    fun i ↦ (S i).2.2.2.2, fun i ↦ (p (S i)).2.1, fun i ↦ (p (S i)).2.2, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have key i := hp (S i)
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ (key i).1, fun i ↦ (key i).2.1, fun i ↦ (key i).2.2.1,
    fun i ↦ (key i).2.2.2.1, fun i ↦ (key i).2.2.2.2.1, fun i ↦ (key i).2.2.2.2.2.1,
    fun i ↦ (key i).2.2.2.2.2.2.1, fun i ↦ (key i).2.2.2.2.2.2.2.1,
    fun i ↦ (key i).2.2.2.2.2.2.2.2.1, fun i ↦ (key i).2.2.2.2.2.2.2.2.2⟩

namespace Steps

variable {Y θ U V ω N F : ℕ → ℝ}

/-- Reflection of the horizontal direction. -/
theorem mirror (H : Steps m r l g μ h Y θ U V ω N F) :
    Steps m r l g μ h Y (fun i ↦ π - θ i) (fun i ↦ -U i) V (fun i ↦ -ω i) N (fun i ↦ -F i) := by
  constructor <;> intro i <;> try simp only [sin_pi_sub, cos_pi_sub, abs_neg]
  · exact H.height i
  · linarith [H.angle i]
  · linarith [H.horizontal i]
  · exact H.vertical i
  · linarith [H.moment i]
  · exact H.nonneg i
  · exact H.cone i
  · exact H.free i
  · intro h1; linarith [H.velocity i h1]
  · intro h1; linarith [H.complementarity i h1]
  · intro h1; linarith [H.slides_left i (by linarith)]
  · intro h1; linarith [H.slides_right i (by linarith)]

/-- The impulses do not increase the kinetic energy. So the velocities grow at most linearly in time. -/
theorem velocity_bound (H : Steps m r l g μ h Y θ U V ω N F) (hm : 0 < m) (hg : 0 ≤ g) (hh : 0 ≤ h)
    {R : ℝ} (hR : 0 ≤ R) (h0 : U 0 ^ 2 + V 0 ^ 2 + (r * ω 0) ^ 2 ≤ R ^ 2) (i : ℕ) :
    U i ^ 2 + V i ^ 2 + (r * ω i) ^ 2 ≤ (R + g * (h * i)) ^ 2 := by
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    obtain ⟨B, hB⟩ : ∃ B, B = R + g * (h * i) := ⟨_, rfl⟩
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    rw [← hB] at ih
    have hpow : N i * (V (i + 1) - l * cos (θ (i + 1)) * ω (i + 1)) +
        F i * (U (i + 1) + l * sin (θ (i + 1)) * ω (i + 1)) ≤ 0 := by
      have h1 : N i * (V (i + 1) - l * cos (θ (i + 1)) * ω (i + 1)) = 0 := by
        by_cases hN : N i = 0
        · rw [hN, zero_mul]
        · rw [H.complementarity i hN, mul_zero]
      have h2 : 0 ≤ μ * N i := (abs_nonneg _).trans (H.cone i)
      rw [h1, zero_add]
      rcases lt_trichotomy (U (i + 1) + l * sin (θ (i + 1)) * ω (i + 1)) 0 with h3 | h3 | h3
      · rw [H.slides_left i h3]; exact mul_nonpos_of_nonneg_of_nonpos h2 h3.le
      · rw [h3, mul_zero]
      · rw [H.slides_right i h3, neg_mul]; exact neg_nonpos.2 (mul_nonneg h2 h3.le)
    have e1 := H.horizontal i; have e2 := H.vertical i; have e3 := H.moment i
    have h4 : m * ((U (i + 1) - U i) * U (i + 1) + (V (i + 1) - (V i - g * h)) * V (i + 1) +
        r ^ 2 * (ω (i + 1) - ω i) * ω (i + 1)) ≤ 0 := by
      have : m * ((U (i + 1) - U i) * U (i + 1) + (V (i + 1) - (V i - g * h)) * V (i + 1) +
        r ^ 2 * (ω (i + 1) - ω i) * ω (i + 1)) = N i * (V (i + 1) - l * cos (θ (i + 1)) * ω (i + 1)) +
        F i * (U (i + 1) + l * sin (θ (i + 1)) * ω (i + 1)) := by
        linear_combination U (i + 1) * e1 + V (i + 1) * e2 + ω (i + 1) * e3
      rw [this]; exact hpow
    have h5 : (U (i + 1) - U i) * U (i + 1) + (V (i + 1) - (V i - g * h)) * V (i + 1) +
        r ^ 2 * (ω (i + 1) - ω i) * ω (i + 1) ≤ 0 := le_of_not_gt fun h ↦ (mul_pos hm h).not_ge h4
    have h6 : -V i ≤ B := by
      have : V i ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg (U i), sq_nonneg (r * ω i)]
      linarith [(abs_le_of_sq_le_sq' this hB0).1]
    have h7 : B * (g * h) ≥ -V i * (g * h) := by
      have := mul_nonneg hg hh; nlinarith
    have h8 : R + g * (h * (i + 1 : ℕ)) = B + g * h := by rw [hB]; push_cast; ring
    rw [h8]
    nlinarith [sq_nonneg (U (i + 1) - U i), sq_nonneg (V (i + 1) - (V i - g * h)),
      sq_nonneg (r * ω (i + 1) - r * ω i)]

theorem sum_vertical (H : Steps m r l g μ h Y θ U V ω N F) (n : ℕ) :
    m * (V n - V 0) = ∑ i ∈ range n, N i - m * g * (h * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; linarith [H.vertical n]

theorem sum_horizontal (H : Steps m r l g μ h Y θ U V ω N F) (n : ℕ) :
    m * (U n - U 0) = ∑ i ∈ range n, F i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; linarith [H.horizontal n]

theorem sum_height (H : Steps m r l g μ h Y θ U V ω N F) (n : ℕ) :
    Y n = Y 0 + h * ∑ i ∈ range n, V i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; linarith [H.height n]

theorem sum_angle (H : Steps m r l g μ h Y θ U V ω N F) (n : ℕ) :
    θ n = θ 0 + h * ∑ i ∈ range n, ω i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; linarith [H.angle n]

/-- The position changes by at most the bound of the angular velocity times the time. -/
theorem angle_sub_le (H : Steps m r l g μ h Y θ U V ω N F) (hh : 0 ≤ h) {B : ℝ} {a b : ℕ}
    (hab : a ≤ b) (hω : ∀ i ≤ b, |ω i| ≤ B) : |θ b - θ a| ≤ B * (h * ((b : ℝ) - a)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih fun i hi ↦ hω i (hi.trans b.le_succ)
    have h2 := mul_le_mul_of_nonneg_left (hω b b.le_succ) hh
    have h3 : |h * ω b| = h * |ω b| := by rw [abs_mul, abs_of_nonneg hh]
    have h4 : θ (b + 1) - θ a = θ b - θ a + h * ω b := by rw [H.angle]; ring
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

theorem abs_sin_sub_le (a b : ℝ) : |sin a - sin b| ≤ |a - b| := by
  have := Real.abs_sin_sub_sin_le a b
  simpa using this

theorem abs_cos_sub_le (a b : ℝ) : |cos a - cos b| ≤ |a - b| := by
  have := Real.abs_cos_sub_cos_le a b
  simpa using this

/-- The angular momentum changes as if the angle were constant, up to a small error. -/
theorem moment_sub_le (H : Steps m r l g μ h Y θ U V ω N F) (hl : 0 ≤ l) {B δ x : ℝ}
    {a b : ℕ} (hab : a ≤ b) (hx : ∀ i ∈ Finset.Icc a b, |θ i - x| ≤ B * δ) :
    |m * r ^ 2 * (ω b - ω a) - l * (sin x * (∑ i ∈ range b, F i - ∑ i ∈ range a, F i) -
      cos x * (∑ i ∈ range b, N i - ∑ i ∈ range a, N i))| ≤
      l * (1 + μ) * (B * δ) * (∑ i ∈ range b, N i - ∑ i ∈ range a, N i) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih fun i hi ↦ hx i (by simp only [Finset.mem_Icc] at hi ⊢; omega)
    have h2 := hx (b + 1) (by simp only [Finset.mem_Icc]; omega)
    have h3 := (abs_sin_sub_le (θ (b + 1)) x).trans h2
    have h4 := (abs_cos_sub_le (θ (b + 1)) x).trans h2
    have h5 := H.nonneg b
    have h6 := H.cone b
    have e : m * r ^ 2 * (ω (b + 1) - ω a) - l * (sin x * (∑ i ∈ range (b + 1), F i -
        ∑ i ∈ range a, F i) - cos x * (∑ i ∈ range (b + 1), N i - ∑ i ∈ range a, N i)) =
        (m * r ^ 2 * (ω b - ω a) - l * (sin x * (∑ i ∈ range b, F i - ∑ i ∈ range a, F i) -
          cos x * (∑ i ∈ range b, N i - ∑ i ∈ range a, N i))) +
        l * (F b * (sin (θ (b + 1)) - sin x) - N b * (cos (θ (b + 1)) - cos x)) := by
      rw [sum_range_succ, sum_range_succ]
      linear_combination H.moment b
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h7 : |l * (F b * (sin (θ (b + 1)) - sin x) - N b * (cos (θ (b + 1)) - cos x))| ≤
        l * (μ * N b * (B * δ) + N b * (B * δ)) := by
      rw [abs_mul, abs_of_nonneg hl]
      gcongr
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; gcongr; exact (abs_nonneg _).trans h6
      · rw [abs_mul, abs_of_nonneg h5]; gcongr
    rw [sum_range_succ]
    linarith

/-- After an impulse the contact point has no normal velocity, up to the drift by gravity. -/
theorem drift (H : Steps m r l g μ h Y θ U V ω N F) (hm : 0 < m) (hr : 0 < r) (hh : 0 ≤ h) (hg : 0 ≤ g) (hl : 0 ≤ l) {B : ℝ}
    {j b : ℕ} (hj : N j ≠ 0) (hjb : j + 1 ≤ b) (hω : ∀ i ≤ b, |ω i| ≤ B) :
    |V b - l * cos (θ b) * ω b| ≤ (g + l * B ^ 2) * (h * ((b : ℝ) - (j + 1 : ℕ))) := by
  induction b, hjb using Nat.le_induction with
  | base => rw [H.complementarity j hj]; simp
  | succ b hjb ih =>
    have hB : 0 ≤ B := (abs_nonneg _).trans (hω 0 (Nat.zero_le _))
    have h1 := ih fun i hi ↦ hω i (hi.trans b.le_succ)
    have h0 : 0 ≤ (g + l * B ^ 2) * (h * ((b : ℝ) - (j + 1 : ℕ))) := (abs_nonneg _).trans h1
    have hK : 0 ≤ (g + l * B ^ 2) * h := by positivity
    have hR : (g + l * B ^ 2) * (h * (((b + 1 : ℕ) : ℝ) - (j + 1 : ℕ))) =
        (g + l * B ^ 2) * (h * ((b : ℝ) - (j + 1 : ℕ))) + (g + l * B ^ 2) * h := by push_cast; ring
    rw [hR]
    by_cases hN : N b = 0
    · have hF : F b = 0 := by have := H.cone b; rw [hN, mul_zero] at this; exact abs_nonpos_iff.1 this
      have hV' : V (b + 1) = V b - g * h := by
        have := H.vertical b
        rw [hN] at this
        have h2 : m * (V (b + 1) - V b + g * h) = 0 := by linarith
        linarith [(mul_eq_zero.1 h2).resolve_left hm.ne']
      have hω' : ω (b + 1) = ω b := by
        have := H.moment b
        rw [hN, hF] at this
        have h2 : m * r ^ 2 * (ω (b + 1) - ω b) = 0 := by linarith
        linarith [(mul_eq_zero.1 h2).resolve_left (by positivity)]
      rw [hV', hω']
      have e : V b - g * h - l * cos (θ (b + 1)) * ω b = (V b - l * cos (θ b) * ω b) +
          (-(g * h) - l * (cos (θ (b + 1)) - cos (θ b)) * ω b) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add h1 ?_)
      have h3 := abs_cos_sub_le (θ (b + 1)) (θ b)
      have h4 : |θ (b + 1) - θ b| ≤ h * B := by
        rw [H.angle, add_sub_cancel_left, abs_mul, abs_of_nonneg hh]
        gcongr; exact hω b b.le_succ
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (mul_nonneg hg hh), abs_mul, abs_mul, abs_of_nonneg hl]
      have h5 : l * |cos (θ (b + 1)) - cos (θ b)| * |ω b| ≤ l * (h * B) * B := by
        gcongr
        · exact h3.trans h4
        · exact hω b b.le_succ
      linarith
    · rw [H.complementarity b hN, abs_zero]; positivity

/-- **The sliding direction cannot turn within a short time.** If the contact point slides to the right at
the end of a short interval, then every impulse in this interval had full friction to the left. The constant
`C` depends only on bounds for the angular velocity and for the sum of the normal impulses. -/
theorem friction_right (hm : 0 < m) (hr : 0 < r) (hg : 0 ≤ g) (hl : 0 ≤ l) (hμ : 0 ≤ μ) {w M : ℝ}
    (hw : 0 ≤ w) (hM : 0 ≤ M) : ∃ C ≥ 0, ∀ (h : ℝ) (Y θ U V ω N F : ℕ → ℝ),
      Steps m r l g μ h Y θ U V ω N F → 0 ≤ h → ∀ (a b : ℕ) (c δ : ℝ), (∀ i ≤ b, |ω i| ≤ w) →
      ∑ i ∈ range b, N i ≤ M → h * ((b : ℝ) - a) ≤ δ → 0 ≤ δ → C * δ < m * c →
      c ≤ U b + l * sin (θ b) * ω b → ∀ j, a ≤ j → j < b → F j = -(μ * N j) := by
  obtain ⟨q, hq⟩ : ∃ q, q = l ^ 2 / r ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = q * (1 + μ) * w * M + m * l * w ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = g + l * w ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 2 * (m * K) + m * g + E := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨E + q * C₂, by positivity, fun h Y θ U V ω N F H hh a b c δ hω hN hδ hδ0 hc hu j haj hjb ↦ ?_⟩
  by_contra hF
  have hNj : N j ≠ 0 := by
    intro h0
    have := H.cone j
    rw [h0, mul_zero] at this
    exact hF (by rw [h0, abs_nonpos_iff.1 this]; simp)
  have hc0 : 0 < c := by
    have : 0 < m * c := lt_of_le_of_lt (by positivity) hc
    exact (pos_iff_pos_of_mul_pos this).1 hm
  -- the last index at which the contact point does not slide to the right
  obtain ⟨u, hud⟩ : ∃ u : ℕ → ℝ, u = fun i ↦ U i + l * sin (θ i) * ω i := ⟨_, rfl⟩
  have huj : u (j + 1) ≤ 0 := by
    by_contra! h1
    exact hF (H.slides_right j (by rw [hud] at h1; exact h1))
  have hub : c ≤ u b := by rw [hud]; exact hu
  classical
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.findGreatest (fun i ↦ u i ≤ 0) b := ⟨_, rfl⟩
  have hi1 : j + 1 ≤ i := by rw [hi]; exact Nat.le_findGreatest hjb huj
  have hi2 : u i ≤ 0 := by
    rw [hi]; exact Nat.findGreatest_spec (P := fun i ↦ u i ≤ 0) hjb huj
  have hib : i ≤ b := by rw [hi]; exact Nat.findGreatest_le b
  have hafter (k) (h1 : i < k) (h2 : k ≤ b) : 0 < u k := by
    rw [hi] at h1
    exact lt_of_not_ge (Nat.findGreatest_is_greatest h1 h2)
  -- from there on all impulses have full friction
  obtain ⟨n, hn⟩ : ∃ n, n = ∑ k ∈ range b, N k - ∑ k ∈ range i, N k := ⟨_, rfl⟩
  have hsub (f : ℕ → ℝ) : ∑ k ∈ range b, f k - ∑ k ∈ range i, f k = ∑ k ∈ Finset.Ico i b, f k :=
    (Finset.sum_Ico_eq_sub f hib).symm
  have hn0 : 0 ≤ n := by rw [hn, hsub]; exact Finset.sum_nonneg fun k _ ↦ H.nonneg k
  have hnM : n ≤ M := by
    have : 0 ≤ ∑ k ∈ range i, N k := Finset.sum_nonneg fun k _ ↦ H.nonneg k
    linarith
  have hFn : ∑ k ∈ range b, F k - ∑ k ∈ range i, F k = -(μ * n) := by
    rw [hn, hsub, hsub, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk := Finset.mem_Ico.1 hk
    have := hafter (k + 1) (by omega) (by omega)
    rw [hud] at this
    exact H.slides_right k this
  have hcast {k k' : ℕ} (h1 : k ≤ k') : (k : ℝ) ≤ k' := by exact_mod_cast h1
  have hbi : h * ((b : ℝ) - i) ≤ δ :=
    (mul_le_mul_of_nonneg_left (by linarith [hcast (show a ≤ i by omega)]) hh).trans hδ
  have hbi0 : 0 ≤ h * ((b : ℝ) - i) := mul_nonneg hh (by linarith [hcast hib])
  obtain ⟨s, hs⟩ : ∃ s, s = sin (θ b) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = cos (θ b) := ⟨_, rfl⟩
  have hsκ : s ^ 2 + κ ^ 2 = 1 := by rw [hs, hκ]; exact sin_sq_add_cos_sq _
  -- the moment
  obtain ⟨e, he⟩ : ∃ e, e = m * r ^ 2 * (ω b - ω i) + l * (n * (μ * s + κ)) := ⟨_, rfl⟩
  have heb : |e| ≤ l * (1 + μ) * (w * δ) * M := by
    have h1 := H.moment_sub_le hl (B := w) (δ := δ) (x := θ b) hib fun k hk ↦ by
      have hk := Finset.mem_Icc.1 hk
      rw [abs_sub_comm]
      refine (H.angle_sub_le hh hk.2 hω).trans ?_
      gcongr
      exact (mul_le_mul_of_nonneg_left (by linarith [hcast hk.1]) hh).trans hbi
    rw [hFn, ← hn, ← hs, ← hκ] at h1
    have h2 : m * r ^ 2 * (ω b - ω i) - l * (s * -(μ * n) - κ * n) = e := by rw [he]; ring
    rw [h2] at h1
    exact h1.trans (by gcongr)
  have hang : |θ b - θ i| ≤ w * δ := (H.angle_sub_le hh hib hω).trans (by gcongr)
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have hωm : m * l * (ω b - ω i) = -(q * (n * (μ * s + κ))) + l / r ^ 2 * e := by
    rw [he, hq]; field_simp; ring
  have herr (x : ℝ) (hx : |x| ≤ 1) : |x * (l / r ^ 2 * e)| ≤ q * (1 + μ) * w * M * δ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ l / r ^ 2)]
    calc |x| * (l / r ^ 2 * |e|) ≤ 1 * (l / r ^ 2 * (l * (1 + μ) * (w * δ) * M)) := by gcongr
      _ = _ := by rw [hq]; ring
  have herr' (x : ℝ) (hx : |x| ≤ w * δ) : |m * l * x * ω i| ≤ m * l * w ^ 2 * δ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m * l)]
    calc m * l * |x| * |ω i| ≤ m * l * (w * δ) * w := by gcongr; exact hω i hib
      _ = _ := by ring
  have hs1 : |s| ≤ 1 := by rw [hs]; exact abs_sin_le_one _
  have hκ1 : |κ| ≤ 1 := by rw [hκ]; exact abs_cos_le_one _
  -- tangential and normal velocity of the contact point
  have hU := H.sum_horizontal b; have hU' := H.sum_horizontal i
  have hV := H.sum_vertical b; have hV' := H.sum_vertical i
  obtain ⟨X, hX⟩ : ∃ X, X = -(n * (μ * (1 + q * s ^ 2) + q * s * κ)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = n * (1 + q * κ ^ 2 + μ * (q * s * κ)) := ⟨_, rfl⟩
  have hX1 : m * c ≤ X + E * δ := by
    have h1 : m * (u b - u i) = X + s * (l / r ^ 2 * e) + m * l * (s - sin (θ i)) * ω i := by
      rw [hud, hX, hs]; dsimp only; rw [← hs]
      linear_combination hU - hU' + hFn + s * hωm
    have h2 := (abs_le.1 (herr s hs1)).2
    have h3 := (abs_le.1 (herr' (s - sin (θ i)) (by rw [hs]; exact (abs_sin_sub_le _ _).trans hang))).2
    have h4 : m * c ≤ m * (u b - u i) := by gcongr; linarith
    rw [hE]; linarith
  have hZ1 : Z ≤ C₂ * δ := by
    have h1 : m * ((V b - l * κ * ω b) - (V i - l * cos (θ i) * ω i)) =
        Z - m * g * (h * ((b : ℝ) - i)) - κ * (l / r ^ 2 * e) - m * l * (κ - cos (θ i)) * ω i := by
      rw [hZ]
      linear_combination hV - hV' - hn - κ * hωm
    have h2 := (abs_le.1 (herr κ hκ1)).2
    have h3 := (abs_le.1 (herr' (κ - cos (θ i)) (by rw [hκ]; exact (abs_cos_sub_le _ _).trans hang))).2
    have h4 : m * g * (h * ((b : ℝ) - i)) ≤ m * g * δ := by gcongr
    have d1 := H.drift hm hr hh hg hl hNj hjb hω
    have d2 := H.drift hm hr hh hg hl hNj hi1 fun k hk ↦ hω k (hk.trans hib)
    rw [← hK, ← hκ] at d1
    rw [← hK] at d2
    have d3 : K * (h * ((b : ℝ) - (j + 1 : ℕ))) ≤ K * δ := by
      gcongr
      exact (mul_le_mul_of_nonneg_left (by linarith [hcast (show a ≤ j + 1 by omega)]) hh).trans hδ
    have d4 : K * (h * ((i : ℝ) - (j + 1 : ℕ))) ≤ K * δ := by
      refine le_trans ?_ d3
      gcongr
    have h5 : m * ((V b - l * κ * ω b) - (V i - l * cos (θ i) * ω i)) ≤ m * (2 * (K * δ)) := by
      gcongr
      linarith [(abs_le.1 d1).2, (abs_le.1 d2).1]
    rw [hC₂, hE]; linarith
  -- the response is positive definite
  have hdet : n * (1 + q) = (1 + q * s ^ 2) * Z + q * s * κ * X := by
    rw [hX, hZ]; linear_combination (-(n * q)) * hsκ
  have hX0 : 0 < X := by
    have : (E + q * C₂) * δ = E * δ + q * C₂ * δ := by ring
    have : 0 ≤ q * C₂ * δ := by positivity
    linarith
  have hAt : 0 ≤ μ * (1 + q * s ^ 2) := by positivity
  have hAtn : q * s * κ < 0 := by
    by_contra! h1
    have : 0 ≤ n * (μ * (1 + q * s ^ 2) + q * s * κ) := by positivity
    rw [hX] at hX0; linarith
  have hn2 : n ≤ C₂ * δ := by
    have h1 : q * s * κ * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hAtn.le hX0.le
    have h2 : (1 + q * s ^ 2) * Z ≤ (1 + q) * (C₂ * δ) := by
      have h3 : s ^ 2 ≤ 1 := by linarith [sq_nonneg κ]
      calc (1 + q * s ^ 2) * Z ≤ (1 + q * s ^ 2) * (C₂ * δ) := by gcongr
        _ ≤ (1 + q * 1) * (C₂ * δ) := by gcongr
        _ = _ := by ring
    have h3 : (1 + q) * n ≤ (1 + q) * (C₂ * δ) := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hX2 : X ≤ q * C₂ * δ := by
    have h1 : -(s * κ) ≤ 1 := by nlinarith [sq_nonneg (s - κ), sq_nonneg (s + κ)]
    have h2 : 0 ≤ n * (μ * (1 + q * s ^ 2)) := by positivity
    calc X ≤ n * (q * -(s * κ)) := by rw [hX]; linarith
      _ ≤ n * (q * 1) := by gcongr
      _ ≤ C₂ * δ * (q * 1) := by gcongr
      _ = _ := by ring
  have : (E + q * C₂) * δ = E * δ + q * C₂ * δ := by ring
  linarith

/-- No impulse acts shortly before the contact point moves upwards. -/
theorem no_impulse (H : Steps m r l g μ h Y θ U V ω N F) (hm : 0 < m) (hr : 0 < r) (hh : 0 ≤ h)
    (hg : 0 ≤ g) (hl : 0 ≤ l) {w c : ℝ} {a b : ℕ} (hω : ∀ i ≤ b, |ω i| ≤ w)
    (hc : (g + l * w ^ 2) * (h * ((b : ℝ) - a)) < c) (hv : c ≤ V b - l * cos (θ b) * ω b) (j : ℕ)
    (haj : a ≤ j) (hjb : j < b) : N j = 0 := by
  by_contra hN
  have h1 := (abs_le.1 (H.drift hm hr hh hg hl hN hjb hω)).2
  have h2 : (g + l * w ^ 2) * (h * ((b : ℝ) - (j + 1 : ℕ))) ≤ (g + l * w ^ 2) * (h * ((b : ℝ) - a)) := by
    have : (a : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast haj.trans j.le_succ
    gcongr
  linarith

theorem sin_add_sub_le (a x : ℝ) : |sin (a + x) - sin a - cos a * x| ≤ x ^ 2 := by
  have h1 : |cos x - 1| ≤ x ^ 2 / 2 := by
    rw [abs_le]; constructor <;> linarith [one_sub_sq_div_two_le_cos (x := x), cos_le_one x, sq_nonneg x]
  have h2 : |sin x - x| ≤ x ^ 2 / 2 := by
    have key {y : ℝ} (hy : 0 < y) : |sin y - y| ≤ y ^ 2 / 2 := by
      rw [abs_le]
      rcases le_or_gt y 3 with h3 | h3
      · have := sin_gt_sub_cube hy
        have : y ^ 3 ≤ 3 * y ^ 2 := by nlinarith [sq_nonneg y]
        constructor <;> linarith [sin_le hy.le, sq_nonneg y]
      · constructor <;> nlinarith [neg_one_le_sin y, sin_le_one y]
    rcases lt_trichotomy x 0 with h | h | h
    · have := key (neg_pos.2 h)
      rw [sin_neg, ← abs_neg] at this
      have e1 : -(-sin x - -x) = sin x - x := by ring
      rwa [e1, neg_sq] at this
    · rw [h]; simp
    · exact key h
  have e : sin (a + x) - sin a - cos a * x = sin a * (cos x - 1) + cos a * (sin x - x) := by
    rw [sin_add]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h3 := mul_le_mul (abs_sin_le_one a) h1 (abs_nonneg _) zero_le_one
  have h4 := mul_le_mul (abs_cos_le_one a) h2 (abs_nonneg _) zero_le_one
  linarith

/-- The contact point goes below the floor by at most a multiple of `h`. -/
theorem floor_bound (H : Steps m r l g μ h Y θ U V ω N F) (hh : 0 ≤ h) (hl : 0 ≤ l) {B w : ℝ}
    (h0 : l * sin (θ 0) ≤ Y 0) {n : ℕ} (hB : ∀ i ≤ n, |V i - l * cos (θ i) * ω i| ≤ B)
    (hω : ∀ i ≤ n, |ω i| ≤ w) : -(h * (B + l * w ^ 2 * (h * n))) ≤ Y n - l * sin (θ n) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  induction n with
  | zero =>
    have : 0 ≤ h * (B + l * w ^ 2 * (h * (0 : ℕ))) := by positivity
    linarith
  | succ n ih =>
    have ih := ih (fun i hi ↦ hB i (hi.trans n.le_succ)) fun i hi ↦ hω i (hi.trans n.le_succ)
    have h1 := sin_add_sub_le (θ n) (h * ω n)
    rw [← H.angle] at h1
    have h2 : (h * ω n) ^ 2 ≤ h ^ 2 * w ^ 2 := by
      have h3 := abs_le.1 (hω n n.le_succ)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' h3.1 h3.2) (sq_nonneg h)
    have h3 : l * (sin (θ (n + 1)) - sin (θ n) - cos (θ n) * (h * ω n)) ≤ l * (h ^ 2 * w ^ 2) := by
      gcongr; exact (abs_le.1 h1).2.trans h2
    have h4 : Y (n + 1) - l * sin (θ (n + 1)) ≥ Y n - l * sin (θ n) +
        h * (V n - l * cos (θ n) * ω n) - l * (h ^ 2 * w ^ 2) := by
      rw [H.height]; linarith
    have e : h * (B + l * w ^ 2 * (h * (n + 1 : ℕ))) =
        h * (B + l * w ^ 2 * (h * n)) + l * (h ^ 2 * w ^ 2) := by push_cast; ring
    rw [e]
    by_cases hv : 0 ≤ V n - l * cos (θ n) * ω n
    · have := mul_nonneg hh hv
      linarith
    · -- the contact point is above the floor
      have h5 : 0 ≤ Y n - l * sin (θ n) := by
        cases n with
        | zero => linarith
        | succ n =>
          by_contra! h6
          exact hv (H.velocity n (by linarith))
      have h6 := mul_le_mul_of_nonneg_left (abs_le.1 (hB n n.le_succ)).1 hh
      have h7 : 0 ≤ h * (l * w ^ 2 * (h * n)) := by positivity
      linarith

/-- The height of the contact point changes slowly. -/
theorem height_sub_le (H : Steps m r l g μ h Y θ U V ω N F) (hh : 0 ≤ h) (hl : 0 ≤ l) {B w : ℝ}
    {a b : ℕ} (hab : a ≤ b) (hB : ∀ i ≤ b, |V i| ≤ B) (hω : ∀ i ≤ b, |ω i| ≤ w) :
    |(Y b - l * sin (θ b)) - (Y a - l * sin (θ a))| ≤ (B + l * w) * (h * ((b : ℝ) - a)) := by
  have h1 : |Y b - Y a| ≤ B * (h * ((b : ℝ) - a)) := by
    clear hω
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have h1 := ih fun i hi ↦ hB i (hi.trans b.le_succ)
      have h2 := mul_le_mul_of_nonneg_left (hB b b.le_succ) hh
      have h3 : |h * V b| = h * |V b| := by rw [abs_mul, abs_of_nonneg hh]
      have h4 : Y (b + 1) - Y a = Y b - Y a + h * V b := by rw [H.height]; ring
      rw [h4]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith
  have h2 := (abs_sin_sub_le (θ b) (θ a)).trans (H.angle_sub_le hh hab hω)
  have e : (Y b - l * sin (θ b)) - (Y a - l * sin (θ a)) =
      (Y b - Y a) - l * (sin (θ b) - sin (θ a)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hl]
  have := mul_le_mul_of_nonneg_left h2 hl
  linarith

end Steps

end LeanPainleve
