import MindFormal.Example.ChoicePreparations.CycleMind
import MindFormal.Run.OwnBox
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The three offered-unit-input menus, numbered AB, BC, CA. -/
def offered (m : Fin 3) : Finset (Fin 6) :=
  if m=0 then {0,1} else if m=1 then {1,2} else {2,0}

def input (m : Fin 3) (i : Fin 6) : ℝ := if i ∈ offered m then 1 else 0

theorem input_bounds (m : Fin 3) : (0 ≤ input m) ∧ ‖input m‖ ≤ 1 := by
  constructor
  · intro i
    simp only [input]
    split_ifs <;> norm_num
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    simp only [input]
    split_ifs <;> norm_num

theorem input_off_sensed (m : Fin 3) (i : Fin 6) (hi : i ∉ mind.sensed) : input m i = 0 := by
  fin_cases m <;> fin_cases i <;> norm_num [mind, data, RationalMind.toInstance,
    input, offered] at *

theorem input_primaries (m : Fin 3) : input m 3=0 ∧ input m 4=0 := by
  fin_cases m <;> norm_num [input, offered]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The declared constant offered input is causal and bounded on every
chronological native history; focus and action records still evolve. -/
def world (G : EquationGround Ω Coord) (m : Fin 3) : ConstructedWorld mind G where
  world := fun _ _ _ ↦ input m
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨1, by norm_num, fun _ _ ↦ (input_bounds m).2⟩ }
  nonnegative := fun _ _ _ _ _ ↦ (input_bounds m).1
  off_sensed := fun _ _ _ _ _ i hi ↦ input_off_sensed m i hi

/-- All three menu arms have the same mind, start and loading; only the
offered input changes. The .3-second horizon is the source deadline. -/
def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3) :
    StateExperiment Ω 6 2 Unit Unit Coord where
  mind := mind
  admission := admitted
  ground := G
  completed := hG
  world := world G m
  start := ⟨fun _ ↦ start, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 3/10
  radius := 5
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ epsilon
  bound_pos := fun _ ↦ epsilon_pos
  amp_bound := by
    intro c z hz hs hu
    change (∑ j, (epsilon * (data.loading c j : ℝ))^2) ≤ epsilon^2
    rcases c with c | (c | (c | c)) <;> simp [data, apply_ite, ite_pow, sq_nonneg]

/-- Every primary delivery is zero under these offered-good protocols,
as specified by the source; neither III nor its innovations are removed. -/
theorem reward_zero (m : Fin 3) : mind.drift.reward (input m) = 0 := by
  funext b
  change (∑ i : {i // i ∈ data.primary}, (data.delivery b i.val : ℝ) * input m i.val) = 0
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨i, hi⟩ := i
  have hu : input m i = 0 := by
    have hh : i=3 ∨ i=4 := by simpa [data] using hi
    rcases hh with rfl | rfl
    · exact (input_primaries m).1
    · exact (input_primaries m).2
  simp [hu]

/-- Actual world evaluation equals the prescribed menu on every good
draw, including after any native focus or act. -/
theorem run_input (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)
    {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z) (t : ℝ) :
    ((experiment G hG m).supportHistory z).input t = input m := by
  let E := experiment G hG m
  have he := constructed_input_formula E.own.data.toPhysicalNoiseData t.toNNReal z
  rw [ite_eq_left hz] at he
  change (E.supportHistory z).input t.toNNReal = input m at he
  exact he

end
end MindFormal.ChoicePreparations.Cycle
