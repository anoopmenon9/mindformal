import MindFormal.Chapters.Ch07Concepts.CoholdingCalendarPrice
set_option linter.style.header false

/-! Finite continuous activity calendars constructed from primitive
phase data. Phases are listed in reverse chronological order; each new
phase smoothly replaces the preceding path, without restarting D4 or II. -/
namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
open CoholdingExample CoholdingCertificate AccessibleOutcome

variable {N : ℕ}

structure CalendarPhase (N : ℕ) where
  start : ℝ
  duration : ℝ
  level : Fin N → ℝ

def phaseRamp (p : CalendarPhase N) (t : ℝ) : ℝ :=
  max (ramp p.duration (t - p.start)) 0

theorem phaseRamp_bounds (p : CalendarPhase N) (t : ℝ) :
    phaseRamp p t ∈ Icc 0 1 := by
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

theorem phaseRamp_lipschitz (p : CalendarPhase N) :
    LipschitzWith ‖p.duration⁻¹‖₊ (phaseRamp p) := by
  change LipschitzWith ‖p.duration⁻¹‖₊
    (fun t : ℝ ↦ max (ramp p.duration (t - p.start)) 0)
  have hs : LipschitzWith 1 (fun t : ℝ ↦ t - p.start) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro s t
    simp only [NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
    exact le_rfl
  simpa only [mul_one, Function.comp_def] using
    ((ramp_lipschitz p.duration).max_const 0).comp
    hs

theorem phaseRamp_before (p : CalendarPhase N) (hd : 0 < p.duration)
    {t : ℝ} (ht : t ≤ p.start) : phaseRamp p t = 0 := by
  apply max_eq_right
  exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le)

theorem phaseRamp_after (p : CalendarPhase N) (hd : 0 < p.duration)
    {t : ℝ} (ht : p.start + p.duration ≤ t) : phaseRamp p t = 1 := by
  have h := ramp_settled hd (show p.duration ≤ t - p.start by linarith)
  simp only [phaseRamp, h, max_eq_left zero_le_one]

def phaseBlend (p : CalendarPhase N) (x : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  (1 - phaseRamp p t) * x t i + phaseRamp p t * p.level i

theorem phaseBlend_bounds (p : CalendarPhase N) (x : ℝ → Fin N → ℝ) {X : ℝ}
    (hx : ∀ t i, x t i ∈ Icc 0 X) (ha : ∀ i, p.level i ∈ Icc 0 X) :
    ∀ t i, phaseBlend p x t i ∈ Icc 0 X := by
  intro t i
  have hr := phaseRamp_bounds p t
  have hf := hx t i
  have hg := ha i
  constructor
  · exact add_nonneg (mul_nonneg (by linarith [hr.2]) hf.1) (mul_nonneg hr.1 hg.1)
  · have h₁ := mul_le_mul_of_nonneg_left hf.2
      (show 0 ≤ 1 - phaseRamp p t by linarith [hr.2])
    have h₂ := mul_le_mul_of_nonneg_left hg.2 hr.1
    dsimp only [phaseBlend]
    nlinarith

/-- A global Lipschitz bill derived from the actual convex ramp,
including the preceding path's variation during the transition. -/
theorem phaseBlend_lipschitz (p : CalendarPhase N) (x : ℝ → Fin N → ℝ)
    {X : ℝ} {L : ℝ≥0} (hx : ∀ i, LipschitzWith L (fun t ↦ x t i))
    (hxB : ∀ t i, x t i ∈ Icc 0 X) (ha : ∀ i, p.level i ∈ Icc 0 X) (i : Fin N) :
    LipschitzWith (L + ‖X‖₊ * ‖p.duration⁻¹‖₊) (fun t ↦ phaseBlend p x t i) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro s t
  have hr := phaseRamp_bounds p s
  have hf := (hx i).norm_sub_le s t
  have hg := (phaseRamp_lipschitz p).norm_sub_le s t
  simp only [coe_nnnorm] at hg
  have hX : 0 ≤ X := (hxB t i).1.trans (hxB t i).2
  have hd : |p.level i - x t i| ≤ X := abs_le.mpr
    ⟨by linarith [(ha i).1, (hxB t i).2], by linarith [(ha i).2, (hxB t i).1]⟩
  have hsplit : phaseBlend p x s i - phaseBlend p x t i =
      (1 - phaseRamp p s) * (x s i - x t i) +
        (phaseRamp p s - phaseRamp p t) * (p.level i - x t i) := by
    unfold phaseBlend
    ring
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Real.norm_eq_abs (1 - phaseRamp p s),
    abs_of_nonneg (by linarith [hr.2] : 0 ≤ 1 - phaseRamp p s),
    Real.norm_eq_abs (p.level i - x t i)]
  have hfirst : (1 - phaseRamp p s) * ‖x s i - x t i‖ ≤ ‖x s i - x t i‖ := by
    nlinarith [norm_nonneg (x s i - x t i), hr.1]
  have hsecond := mul_le_mul_of_nonneg_left hd (norm_nonneg (phaseRamp p s - phaseRamp p t))
  have hsum := add_le_add hfirst hsecond
  have hscaled := mul_le_mul_of_nonneg_right hg hX
  apply hsum.trans
  simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs X,
    abs_of_nonneg hX]
  nlinarith

def rampCalendar : List (CalendarPhase N) → ℝ → Fin N → ℝ
  | [] => fun _ _ ↦ 0
  | p :: ps => phaseBlend p (rampCalendar ps)

def rampCalendarL (X : ℝ) : List (CalendarPhase N) → ℝ≥0
  | [] => 0
  | p :: ps => rampCalendarL X ps + ‖X‖₊ * ‖p.duration⁻¹‖₊

theorem rampCalendar_bounds {X : ℝ} (hX : 0 ≤ X) (ps : List (CalendarPhase N))
    (hlevels : ∀ p ∈ ps, ∀ i, p.level i ∈ Icc 0 X) :
    ∀ t i, rampCalendar ps t i ∈ Icc 0 X := by
  induction ps with
  | nil => intro t i; exact ⟨le_rfl, hX⟩
  | cons p ps ih =>
    exact phaseBlend_bounds p _ (ih (fun q hq ↦ hlevels q (List.mem_cons_of_mem p hq)))
      (hlevels p (List.mem_cons_self))

theorem rampCalendar_lipschitz {X : ℝ} (hX : 0 ≤ X) (ps : List (CalendarPhase N))
    (hlevels : ∀ p ∈ ps, ∀ i, p.level i ∈ Icc 0 X) :
    ∀ i, LipschitzWith (rampCalendarL X ps) (fun t ↦ rampCalendar ps t i) := by
  induction ps with
  | nil => intro i; exact LipschitzWith.const 0
  | cons p ps ih =>
    have ht : ∀ q ∈ ps, ∀ i, q.level i ∈ Icc 0 X :=
      fun q hq ↦ hlevels q (List.mem_cons_of_mem p hq)
    exact phaseBlend_lipschitz p _ (ih ht) (rampCalendar_bounds hX ps ht)
      (hlevels p (List.mem_cons_self))

theorem rampCalendar_before (ps : List (CalendarPhase N)) {t : ℝ}
    (hp : ∀ p ∈ ps, 0 < p.duration ∧ t ≤ p.start) : rampCalendar ps t = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hhead := hp p (List.mem_cons_self)
    have htail := ih (fun q hq ↦ hp q (List.mem_cons_of_mem p hq))
    funext i
    simp only [rampCalendar, phaseBlend, phaseRamp_before p hhead.1 hhead.2,
      htail, Pi.zero_apply, sub_zero, one_mul, zero_mul, add_zero]

theorem rampCalendar_zero (ps : List (CalendarPhase N))
    (hp : ∀ p ∈ ps, 0 < p.duration ∧ 0 ≤ p.start) : rampCalendar ps 0 = 0 :=
  rampCalendar_before ps hp

theorem rampCalendar_latest (p : CalendarPhase N) (ps : List (CalendarPhase N))
    (hd : 0 < p.duration) {t : ℝ} (ht : p.start + p.duration ≤ t) :
    rampCalendar (p :: ps) t = p.level := by
  funext i
  simp only [rampCalendar, phaseBlend, phaseRamp_after p hd ht, sub_self,
    zero_mul, one_mul, zero_add]

/-- A gap following an earlier completed ramp retains the earlier
activity. The later ramp begins from that carried value. -/
theorem rampCalendar_gap (p q : CalendarPhase N) (ps : List (CalendarPhase N))
    (hp : 0 < p.duration) (hq : 0 < q.duration) {t : ℝ}
    (ht : q.start + q.duration ≤ t ∧ t ≤ p.start) :
    rampCalendar (p :: q :: ps) t = q.level := by
  funext i
  simp only [rampCalendar, phaseBlend, phaseRamp_before p hp ht.2,
    sub_zero, one_mul, zero_mul, add_zero]
  exact congrFun (rampCalendar_latest q ps hq ht.1) i

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every finite primitive ramp/gap calendar in the fixed constant-input
corner receives a positive original-ground C6 price. The complete bank,
trace and quiet native clocks are constructed, rather than input fields. -/
theorem native_finite_ramp_calendar (H : ℝ≥0) (hH : 0 < H) (P : Parameters)
    {e X δ : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N))
    (hG : CompletedEquationGround G) (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i)
    (ps : List (CalendarPhase N)) (hX : 0 ≤ X)
    (hlevels : ∀ p ∈ ps, ∀ i, p.level i ∈ Icc 0 X)
    (hp : ∀ p ∈ ps, 0 < p.duration ∧ 0 ≤ p.start)
    (hδ : 0 < δ) (hXδ : X + δ < 2) :
    ∃ W : ℝ → RelationBank N, ∃ hW : Continuous W, W 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) H, W t = ∫ s in (0 : ℝ)..t,
        calendarRelation P (rampCalendar ps) (calendarTrace P (rampCalendar ps))
          (fun _ ↦ U) s (W s)) ∧
      ∃ b : ℝ, 0 < b ∧ 0 < calendarPrice H P (rampCalendar ps) W U e b ∧
        calendarPrice H P (rampCalendar ps) W U e b ≤ G.μ.real
          (nativeCorridor (setting H N P he G hG U hU)
            (calendarPath H P (rampCalendar ps) W
              (continuous_pi (fun i ↦ (rampCalendar_lipschitz hX ps hlevels i).continuous))
              hW) δ) := by
  exact native_calendar_positive H hH P he G hG (rampCalendar ps) U
    (rampCalendar_lipschitz hX ps hlevels) (rampCalendar_zero ps hp) hX
    (fun t _ i ↦ rampCalendar_bounds hX ps hlevels t i) hU hδ hXδ

end
end MindFormal.ConceptPreparation
