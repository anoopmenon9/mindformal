import MindFormal.Example.A695LearningValue.OverlapMargins
import MindFormal.Run.ReadinessEvents

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- D7 at the retention endpoint, with every member of the two-content
set included. This uses the actual continuing learner's activity. -/
def overlapHolding (d i : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (j : Fin 9) : Set Ω :=
  {ω | ∀ b : Fin 2, 9 / 100 ≤ mindActivity
    ((testRun d i G hG ω).state (trainEnd mainBank + readDelay)) (named j b)}

theorem overlap_holding_measurable (d i : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (j : Fin 9) : MeasurableSet (overlapHolding d i G hG j) := by
  let E := experiment (completeProgram mainBank (testTail d (testAmplitude i)))
    (complete_program_nonnegative mainBank _ (test_tail_nonnegative d (amplitude_bounds i))) G hG
  have htime : 0 ≤ trainEnd mainBank + readDelay := by
    have h1 := (training_duration_bounds mainBank).1
    have h2 := read_delay_bounds.1
    linarith
  let t : ℝ≥0 := ⟨trainEnd mainBank + readDelay, htime⟩
  have hm (b : Fin 2) : Measurable (fun ω ↦ mindActivity
      ((testRun d i G hG ω).state (trainEnd mainBank + readDelay)) (named j b)) := by
    have hh := ((Readiness.activity_adapted E (named j b)) t).measurable.mono
      (G.filtration.le _) le_rfl
    exact hh
  convert MeasurableSet.iInter (fun b ↦ measurableSet_le
    (measurable_const : Measurable (fun _ : Ω ↦ (9 / 100 : ℝ))) (hm b)) using 1
  ext ω
  simp [overlapHolding]

theorem overlap_actual_error (d i : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) {ω : Ω} (hr : TestRealization d i G hG ω)
    (j : Fin 9) (b : Fin 2) :
    |mindActivity ((testRun d i G hG ω).state (trainEnd mainBank + readDelay)) (named j b) -
      (testReference d i).path overlapRead (named j b)| < 1 / 5000 := by
  have hh := hr.activity overlapRead
  have hc := norm_le_pi_norm (mindActivity ((testRun d i G hG ω).state
    (trainEnd mainBank + readDelay)) - (testReference d i).path overlapRead) (named j b)
  have hc' : |mindActivity ((testRun d i G hG ω).state (trainEnd mainBank + readDelay)) (named j b) -
      (testReference d i).path overlapRead (named j b)| ≤
      ‖mindActivity ((testRun d i G hG ω).state (trainEnd mainBank + readDelay)) -
        (testReference d i).path overlapRead‖ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hc
  exact hc'.trans_lt hh

theorem overlap_actual_verdict (d i : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) {ω : Ω} (hr : TestRealization d i G hG ω) :
    (ω ∈ overlapHolding d i G hG 0 ↔ d.val ≤ i.val) ∧
      (0 < d.val → ω ∈ overlapHolding d i G hG (d.castLE (by decide : 4 ≤ 9))) := by
  constructor
  · constructor
    · intro hhold
      by_contra hn
      have hm := (overlap_target_margin d i 0).2 (lt_of_not_ge hn)
      have he := (abs_lt.mp (overlap_actual_error d i G hG hr 0 0)).2
      have hh := hhold 0
      linarith
    · intro hdi b
      have hm := (overlap_target_margin d i b).1 hdi
      have he := (abs_lt.mp (overlap_actual_error d i G hG hr 0 b)).1
      linarith
  · intro hd b
    have hm := overlap_competitor_margin d i hd b
    have he := (abs_lt.mp (overlap_actual_error d i G hG hr (d.castLE (by decide : 4 ≤ 9)) b)).1
    linarith

/-- Full blank teaching and both moving writers are retained in the
native event. The charged bill is exactly the source's 4*360/log1440 bill;
the installed sharper row union bound is only used to prove it. -/
theorem overlap_native_event (d i : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 4 * 360 * Real.exp (-bN ^ 2 / (2 * noise ^ 2 * Htot)) ≤ G.μ.real good ∧
      ∀ ω ∈ good, TestRealization d i G hG ω ∧
        (ω ∈ overlapHolding d i G hG 0 ↔ d.val ≤ i.val) ∧
        (0 < d.val → ω ∈ overlapHolding d i G hG (d.castLE (by decide : 4 ≤ 9))) := by
  obtain ⟨good, hm, hp, hr⟩ := test_event d i G hG
  refine ⟨good, hm, ?_, fun ω hω ↦ ⟨hr ω hω, overlap_actual_verdict d i G hG (hr ω hω)⟩⟩
  rw [printed_noise_bill]
  linarith [show 0 ≤ zeta by norm_num [zeta]]

theorem overlap_point_probability (d i : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) :
    |G.μ.real (overlapHolding d i G hG 0) - (if d.val ≤ i.val then 1 else 0)| ≤ zeta := by
  let : IsProbabilityMeasure G.μ := G.probability
  obtain ⟨good, hm, hp, hr⟩ := overlap_native_event d i G hG
  rw [printed_noise_bill] at hp
  have h0 := measureReal_nonneg (μ := G.μ) (s := overlapHolding d i G hG 0)
  have h1 : G.μ.real (overlapHolding d i G hG 0) ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ := G.μ) (subset_univ (overlapHolding d i G hG 0)))
  by_cases hdi : d.val ≤ i.val
  · rw [ite_eq_left hdi, abs_le]
    have hsub : good ⊆ overlapHolding d i G hG 0 := fun ω hω ↦ (hr ω hω).2.1.mpr hdi
    have hh := measureReal_mono (μ := G.μ) hsub
    constructor <;> linarith [show 0 ≤ zeta by norm_num [zeta]]
  · rw [ite_eq_right hdi, sub_zero, abs_of_nonneg h0]
    have hsub : overlapHolding d i G hG 0 ⊆ goodᶜ := by
      intro ω hω hg
      exact hdi ((hr ω hg).2.1.mp hω)
    have hh := measureReal_mono (μ := G.μ) hsub
    rw [measureReal_compl hm, probReal_univ] at hh
    linarith

end
end MindFormal.A695LearningValue
