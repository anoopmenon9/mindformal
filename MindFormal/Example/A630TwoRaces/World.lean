import MindFormal.Example.A630TwoRaces.Family
import MindFormal.Run.A630TwoRaces.Prepared
import MindFormal.Run.A630TwoRaces.Prefix
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem raceMind_amplitude (noise f bar : ℝ) (z : InstanceArguments 3 2 Unit Unit) :
    (raceMind noise f bar).amplitude z = PageFamily.matrix noise :=
  A595Carried.Nonidentification.amplitude_eq noise z

def raceMind_noise (noise f bar : ℝ) : ConstantInstanceNoise (raceMind noise f bar) :=
  ⟨PageFamily.matrix noise, raceMind_amplitude noise f bar⟩

theorem raceMind_row (noise f bar : ℝ) (z : InstanceArguments 3 2 Unit Unit)
    (c : RaceCoord) :
    (∑' j, ‖(raceMind noise f bar).amplitude z c j‖ₑ ^ 2) ≤
      ENNReal.ofReal (noise ^ 2) := by
  rw [raceMind_amplitude, tsum_fintype]
  have hr : (∑ j, (PageFamily.matrix noise c j) ^ 2) ≤ noise ^ 2 := by
    rcases c with c | (c | (c | c)) <;>
      simp [PageFamily.matrix, ite_pow, sq_nonneg]
  calc
    _ = ENNReal.ofReal (∑ j, (PageFamily.matrix noise c j) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hr

/-- The two unmodified TR1.19 receipts agree through the printed switch
time. The second changes only H, and both remain bounded causal worlds. -/
def raceInput (switched : Bool) (t : ℝ≥0) : Fin 3 → ℝ :=
  if switched = true ∧ (1/100 : ℝ) < t then ![1000, 8, 1] else ![10, 8, 1]

theorem raceInput_measurable (switched : Bool) : Measurable (raceInput switched) := by
  unfold raceInput
  cases switched
  · simpa only [Bool.false_eq_true, false_and, ite_false] using
      (measurable_const : Measurable (fun _ : ℝ≥0 ↦ (![10, 8, 1] : Fin 3 → ℝ)))
  · simpa only [true_and] using
      (Measurable.ite (measurableSet_lt measurable_const measurable_coe_nnreal_real)
        (measurable_const : Measurable (fun _ : ℝ≥0 ↦ (![1000, 8, 1] : Fin 3 → ℝ)))
        (measurable_const : Measurable (fun _ : ℝ≥0 ↦ (![10, 8, 1] : Fin 3 → ℝ))))

theorem raceInput_bound (switched : Bool) (t : ℝ≥0) :
    ‖raceInput switched t‖ ≤ (1000 : ℝ≥0) := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  fin_cases i <;> simp [raceInput] <;> split_ifs <;> norm_num

theorem raceInput_nonnegative (switched : Bool) (t : ℝ≥0) :
    0 ≤ raceInput switched t := by
  intro i
  fin_cases i <;> simp [raceInput] <;> split_ifs <;> norm_num

theorem raceInput_same (t : ℝ≥0) (ht : (t : ℝ) ≤ 1 / 100) :
    raceInput true t = raceInput false t := by
  simp only [raceInput, true_and, Bool.false_eq_true, false_and, ite_false,
    ite_eq_right_iff]
  intro h
  exact False.elim (not_lt_of_ge ht h)

def racePrepared {noise f : ℝ} (hn : 0 < noise) (hf : 0 < f) (bar : ℝ)
    (switched : Bool) : Prepared (raceMind noise f bar) where
  admission := raceMind_admitted hn hf
  noise := raceMind_noise noise f bar
  start := raceInitial
  input := raceInput switched
  measurable := raceInput_measurable switched
  bound := 1000
  bounded := raceInput_bound switched
  nonnegative := raceInput_nonnegative switched
  off_sensed := by
    intro t i hi
    exact False.elim (hi (Finset.mem_univ i))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise f : ℝ} (hn : 0 < noise) (hf : 0 < f) (bar : ℝ) (switched : Bool)

abbrev raceExperiment := (racePrepared hn hf bar switched).experiment hB hnull

theorem raceExperiment_member :
    (raceExperiment hB hnull hn hf bar switched).observed.member () =
      raceMind noise f bar := rfl

theorem raceExperiment_bracket (H : ℝ≥0) (stop : Ω → WithTop ℝ≥0)
    (ω : Ω) (c : RaceCoord) :
    CompleteProjection.stoppedBracket (raceExperiment hB hnull hn hf bar switched)
      () (coordinateWeight c) H stop ω ≤ ENNReal.ofReal (noise ^ 2 * (H : ℝ)) := by
  apply bracket_before
  intro t ht hstop
  exact raceMind_row noise f bar _ c

end
end MindFormal.A630TwoRaces
