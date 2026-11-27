import MindFormal.Example.A695LearningValue.OverlapHolding
import MindFormal.Run.A617Choice.ExperimentPrefix

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The calendar agrees also at zero; its nonempty teaching prefix has
positive stage durations. No test arm is sampled during preparation. -/
theorem overlap_calendar_prefix (B : Bank) (tail : List Stage) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (trainEnd B)) :
    calendarInput (completeProgram B tail) t = calendarInput (training B) t := by
  by_cases hp : 0 < t
  · exact calendar_prefix (training B) tail ⟨hp, ht.2⟩
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt hp) ht.1
    subst t
    have hn : training B ≠ [] := by
      intro he
      have hh := training_stage_count B
      rw [he] at hh
      simp only [List.length_nil] at hh
      omega
    cases he : training B with
    | nil => exact (hn he).elim
    | cons s ss =>
      have hs := (training_stage_positive B s (he ▸ List.mem_cons_self)).1.le
      simp [completeProgram, he, calendarInput, hs]

def overlapConstantNoise : ConstantInstanceNoise (mind noise) where
  matrix := (mind noise).amplitude (0, 0, 0)
  constant := fun _ ↦ rfl

/-- The same original sources, zero start and full primitive instance
produce exactly one teaching history, independently of every later arm.
This invokes native coupled uniqueness, including endogenous focus. -/
theorem overlap_preparation_common (d i e j : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) (trainEnd mainBank),
      (testRun d i G hG ω).state t = (testRun e j G hG ω).state t := by
  let E := experiment (completeProgram mainBank (testTail d (testAmplitude i)))
    (complete_program_nonnegative mainBank _ (test_tail_nonnegative d (amplitude_bounds i))) G hG
  let F := experiment (completeProgram mainBank (testTail e (testAmplitude j)))
    (complete_program_nonnegative mainBank _ (test_tail_nonnegative e (amplitude_bounds j))) G hG
  let T : ℝ≥0 := ⟨trainEnd mainBank, (training_duration_bounds mainBank).1.le⟩
  have hT : T ≤ E.horizon := by
    change trainEnd mainBank ≤ Htot
    have hh := (training_duration_bounds mainBank).2
    have hp : 0 < H := by norm_num [H]
    dsimp [Htot]
    linarith
  apply A617Choice.experiments_world_before E F rfl rfl (fun _ ↦ rfl)
    overlapConstantNoise T hT hT
  intro ω t ht h
  change calendarInput (completeProgram mainBank (testTail d (testAmplitude i))) t =
    calendarInput (completeProgram mainBank (testTail e (testAmplitude j))) t
  rw [overlap_calendar_prefix mainBank _ ⟨ht.1, ht.2.le⟩,
    overlap_calendar_prefix mainBank _ ⟨ht.1, ht.2.le⟩]

/-- One almost-sure common preparation for all four concurrent-set
conditions and all four independently sampled amplitudes. -/
theorem overlap_all_preparations_common (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ d i : Fin 4, ∀ t ∈ Icc (0 : ℝ) (trainEnd mainBank),
      (testRun d i G hG ω).state t = (testRun 0 0 G hG ω).state t := by
  exact ae_all_iff.mpr (fun d ↦ ae_all_iff.mpr (fun i ↦
    overlap_preparation_common d i 0 0 G hG))

end
end MindFormal.A695LearningValue
