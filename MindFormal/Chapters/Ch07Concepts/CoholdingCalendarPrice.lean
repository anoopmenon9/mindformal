import MindFormal.Chapters.Ch07Concepts.CoholdingCalendarInnovation
import MindFormal.Chapters.Ch07Concepts.CoholdingSourcePrice
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open CoholdingExample AccessibleOutcome CoholdingCertificate

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def calendarPrice (H : ℝ≥0) (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (U : Fin N → ℝ) (e b : ℝ) : ℝ :=
  (BrownianAbsorption.lowerFactor
    (Real.pi ^ 2 * e ^ 2 * (H : ℝ) / (8 * b ^ 2)) ^ Fintype.card (Sources N)) ^ 2 *
      Real.exp (-(∑ i, ∫ t in Ioc (0 : ℝ) (H : ℝ),
        (deriv (calendarActivityControl P x W U i) t) ^ 2 / e ^ 2))

theorem calendarRawControl_activity_energy (H : ℝ≥0) (P : Parameters)
    (x : ℝ → Fin N → ℝ) (W : ℝ → RelationBank N) (U : Fin N → ℝ) (e : ℝ) :
    (∑ j ∈ activityCoordinates N, ∫ t in Ioc (0 : ℝ) (H : ℝ),
      (deriv (calendarRawControl P x W U j) t) ^ 2 / e ^ 2) =
      ∑ i, ∫ t in Ioc (0 : ℝ) (H : ℝ),
        (deriv (calendarActivityControl P x W U i) t) ^ 2 / e ^ 2 := by
  rw [activityCoordinates, Finset.sum_image]
  · rfl
  · intro i hi j hj hij
    exact Sum.inl.inj (Sum.inr.inj hij)

theorem calendar_interior (H : ℝ≥0) (P : Parameters) {x : ℝ → Fin N → ℝ}
    {W : ℝ → RelationBank N} (hx : Continuous x) (hW : Continuous W)
    {X δ : ℝ} (hX : 0 ≤ X)
    (hxB : ∀ s ∈ Icc (0 : ℝ) H, ∀ i, x s i ∈ Icc 0 X) (t : HorizonTime H) :
    InFormationInterior (X + δ) (‖calendarPath H P x W hx hW‖ + δ) δ δ
      (calendarPath H P x W hx hW t) := by
  refine ⟨calendarState_physical P W hx hX t.property hxB, ?_, ?_, ?_, ?_⟩
  · intro i
    change x t i + δ ≤ X + δ
    linarith [(hxB t t.property i).2]
  · intro i
    change calendarTrace P x t i + δ ≤ X + δ
    linarith [(calendarTrace_bounds P hx hX t.property hxB i).2]
  · intro i j
    have hb := (norm_le_pi_norm (calendarPath H P x W hx hW t) (.inl (i, j))).trans
      (ContinuousMap.norm_coe_le_norm (calendarPath H P x W hx hW) t)
    change |mindRelation (calendarPath H P x W hx hW t) i j| ≤
      ‖calendarPath H P x W hx hW‖ at hb
    linarith
  · intro i
    change |(0 : ℝ)| + δ ≤ δ
    norm_num

def sourceCalendarError (H : ℝ≥0) (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (hx : Continuous x) (hW : Continuous W)
    (U : Fin N → ℝ) (X δ b : ℝ) : ℝ :=
  2 * b * Real.exp (2 * sourceLK N P ‖U‖ (X + δ)
    (‖calendarPath H P x W hx hW‖ + δ) δ * H)

/-- Price a constructed continuous calendar from the plain start on
the admitted original ground. Every ramp/gap time enters its integral
equation and energy; no phase reset, assigned relation control, state
enclosure, native-event inclusion or probability is supplied. The bank
equation is discharged by the existence theorem in the next declaration. -/
theorem native_calendar_price (H : ℝ≥0) (hH : 0 < H) (P : Parameters)
    {e X δ b : ℝ} {L : ℝ≥0} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    {x : ℝ → Fin N → ℝ} {W : ℝ → RelationBank N} (U : Fin N → ℝ)
    (hx : ∀ i, LipschitzWith L (fun t ↦ x t i)) (hW : Continuous W)
    (hx₀ : x 0 = 0) (hW₀ : W 0 = 0) (hX : 0 ≤ X)
    (hxB : ∀ s ∈ Icc (0 : ℝ) H, ∀ i, x s i ∈ Icc 0 X) (hU : ∀ i, 0 ≤ U i)
    (hWeq : ∀ t ∈ Icc (0 : ℝ) H, W t = ∫ s in (0 : ℝ)..t,
      calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s))
    (hδ : 0 < δ) (hXδ : X + δ < 2) (hb : 0 < b)
    (hclose : sourceCalendarError H P x W (continuous_pi (fun i ↦ (hx i).continuous))
      hW U X δ b < δ) :
    0 < calendarPrice H P x W U e b ∧ calendarPrice H P x W U e b ≤
      G.μ.real (nativeCorridor (setting H N P he G hG U hU)
        (calendarPath H P x W (continuous_pi (fun i ↦ (hx i).continuous)) hW) δ) := by
  let := G.probability
  have hxc : Continuous x := continuous_pi (fun i ↦ (hx i).continuous)
  have hp := DeterministicBrownianShift.Joint.ct1_scaled_tube_price
    (groundFiltration G) hH (fun _ ↦ e) (fun _ ↦ he) (calendarRawControl P x W U)
    (calendarRawControl_ac P U hx hW H) (calendarRawControl_zero P x W U)
    (calendarRawControl_memLp P U hx hW H) (activityCoordinates N)
    (calendarRawControl_nonactivity P x W U) hb
  rw [calendarRawControl_activity_energy] at hp
  have hinc := source_rawTube_native H P he G hG U hU (calendarRawControl P x W U)
    (calendarPath H P x W hxc hW) (add_nonneg hX hδ.le)
    (add_nonneg (norm_nonneg _) hδ.le) hXδ hδ hb (fun i ↦ norm_le_pi_norm U i)
    (calendar_interior H P hxc hW hX hxB) (calendarState_zero P hx₀ hW₀)
    (calendarPath_innovation H P he G hG U hxc hW hx₀ hX hxB hU hWeq) hclose
  have hp' : 0 < calendarPrice H P x W U e b ∧ calendarPrice H P x W U e b ≤
      G.μ.real {ω | ∀ j, ∀ t ≤ H,
        |e * G.brownian j t ω - calendarRawControl P x W U j (t : ℝ)| < b} := by
    simpa only [calendarPrice, Sources, Finset.prod_const, Finset.card_univ,
      Fintype.card_eq_nat_card] using hp
  exact ⟨hp'.1, hp'.2.trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc))⟩

/-- A complete existence certificate for every finite Lipschitz activity
calendar in this constant-input source corner. Its full bank is constructed
from zero and both clocks are derived quiet. This does not claim the
particular acquired forward/return or comparison margins of CC1/CC5/CC6. -/
theorem native_calendar_positive (H : ℝ≥0) (hH : 0 < H) (P : Parameters)
    {e X δ : ℝ} {L : ℝ≥0} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (x : ℝ → Fin N → ℝ) (U : Fin N → ℝ)
    (hx : ∀ i, LipschitzWith L (fun t ↦ x t i)) (hx₀ : x 0 = 0)
    (hX : 0 ≤ X) (hxB : ∀ s ∈ Icc (0 : ℝ) H, ∀ i, x s i ∈ Icc 0 X)
    (hU : ∀ i, 0 ≤ U i) (hδ : 0 < δ) (hXδ : X + δ < 2) :
    ∃ W : ℝ → RelationBank N, ∃ hW : Continuous W, W 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) H, W t = ∫ s in (0 : ℝ)..t,
        calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s)) ∧
      ∃ b : ℝ, 0 < b ∧ 0 < calendarPrice H P x W U e b ∧
        calendarPrice H P x W U e b ≤ G.μ.real
          (nativeCorridor (setting H N P he G hG U hU)
            (calendarPath H P x W (continuous_pi (fun i ↦ (hx i).continuous)) hW) δ) := by
  have hxc : Continuous x := continuous_pi (fun i ↦ (hx i).continuous)
  obtain ⟨W, hW, hW₀, hWeq, _, _⟩ := calendar_bank_exists P H.coe_nonneg hX hX
    (norm_nonneg U) x (calendarTrace P x) (fun _ ↦ U) hxc (calendarTrace_continuous P hxc)
    continuous_const (fun t ht i ↦ by rw [abs_of_nonneg (hxB t ht i).1]; exact (hxB t ht i).2)
    (fun t ht i ↦ by
      rw [abs_of_nonneg (calendarTrace_bounds P hxc hX ht hxB i).1]
      exact (calendarTrace_bounds P hxc hX ht hxB i).2)
    (fun _ _ i ↦ norm_le_pi_norm U i) 0
  have heq : ∀ t ∈ Icc (0 : ℝ) H, W t = ∫ s in (0 : ℝ)..t,
      calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s) := by
    intro t ht
    simpa only [zero_add] using hWeq t ht
  let C := 2 * Real.exp (2 * sourceLK N P ‖U‖ (X + δ)
    (‖calendarPath H P x W hxc hW‖ + δ) δ * H)
  have hC : 0 < C := mul_pos (by norm_num) (Real.exp_pos _)
  let b := δ / (C + 1)
  have hb : 0 < b := div_pos hδ (by positivity)
  have hc : sourceCalendarError H P x W hxc hW U X δ b < δ := by
    have hd : C * (δ / (C + 1)) < δ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < C + 1)]
      nlinarith
    convert hd using 1
    dsimp only [sourceCalendarError, C, b]
    ring
  exact ⟨W, hW, hW₀, heq, b, hb,
    native_calendar_price H hH P he G hG U hx hW hx₀ hW₀ hX hxB hU heq hδ hXδ hb hc⟩

end
end MindFormal.ConceptPreparation
