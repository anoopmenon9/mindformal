import MindFormal.Example.A640Arithmetic.Answers
import MindFormal.Run.A595Carried.Episodes
import MindFormal.Run.A595Carried.FirstReturn
import MindFormal.Run.A641Practice.CoordinateBound

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
abbrev Coord := TaskPreparations.Coord 8
abbrev State := MindState (Fin 8) 2 Unit Unit

def rootTiny : ℝ := 1/10^(40:ℕ)
theorem rootTiny_sq : rootTiny^2=tiny := by norm_num [rootTiny,tiny]
theorem rootTiny_pos : 0 < rootTiny := by norm_num [rootTiny]

/-- The common acquired response bank is deliberately unbalanced: the
untaught arm retains W_zh=-150 while its checking link begins at twenty. -/
def links (i j : Fin 8) : ℚ := if i=2 ∧ j=1 then 20 else checkingLinks (3/2) i j
def activities : Fin 8 → ℚ := ![0,0,0,1/2,0,1/5,0,0]
def sourceData := TaskPreparations.data 6 links 0 activities checkingTrace tinyQ (2*tinyQ)
  (4/25) 20 (fun i ↦ i==3 || i==4)

theorem source_admissible : sourceData.Admissible := by
  apply data_admissible <;> norm_num [tinyQ]

def sourceMind := TaskPreparations.mind sourceData source_admissible
def initial : PhysicalState 8 2 Unit Unit :=
  prepared links 0 activities checkingTrace
    (by intro i;fin_cases i <;> norm_num [activities])
    (by intro i;fin_cases i <;> norm_num [checkingTrace])

/-- One teaching unit, one hundred physical preparation units and the
ten-unit query are inputs fixed before the run. No coordinate is reset. -/
def baseline (taught : Bool) (t : ℝ) : Fin 8 → ℝ :=
  if t ≤ 1 then ![0,0,if taught then 325/(2*tiny) else 0,0,0,0,tiny,tiny/2]
  else if t ≤ 101 then ![(11/100)/rootTiny,0,0,0,0,(89/100)/rootTiny-10,tiny,tiny/2]
  else checkingReceived (1/10)

theorem baseline_measurable (taught : Bool) : Measurable (baseline taught) := by
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const)

theorem baseline_nonnegative (taught : Bool) (t : ℝ) (i : Fin 8) : 0 ≤ baseline taught t i := by
  unfold baseline
  split_ifs <;> fin_cases i <;> cases taught <;>
    norm_num [rootTiny,tiny,checkingReceived]

theorem baseline_bound (taught : Bool) (t : ℝ) (i : Fin 8) : baseline taught t i ≤ 163/tiny := by
  unfold baseline
  split_ifs <;> fin_cases i <;> cases taught <;>
    norm_num [rootTiny,tiny,checkingReceived]

def returned (taught : Bool) (p : ℝ × FiniteActionHistory (Fin 8)) : Fin 8 → ℝ :=
  TaskPreparations.returned 6 (baseline taught p.1) 10 checkingCode p.1 p.2

theorem returned_measurable (taught : Bool) : Measurable (returned taught) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp ((baseline_measurable taught).comp measurable_fst)).add
    ((measurable_of_finite (fun mark ↦ bonus 6 checkingCode mark i)).comp (pulseMark_measurable 10))

theorem returned_bounds (taught : Bool) (p : ℝ × FiniteActionHistory (Fin 8)) (i : Fin 8) :
    returned taught p i∈Icc (0:ℝ) (164/tiny) := by
  have hb := bonus_bounds 6 checkingCode checking_code (pulseMark 10 p.1 p.2) i
  change baseline taught p.1 i+_∈Icc (0:ℝ) _
  constructor
  · exact add_nonneg (baseline_nonnegative taught p.1 i) hb.1
  · have hh := baseline_bound taught p.1 i
    have he : 163/tiny+2*tiny^2 ≤ 164/tiny := by norm_num [tiny]
    linarith

def program (taught : Bool) : A595Carried.InputProgram 8 where
  read := returned taught
  measurable := returned_measurable taught
  bound := 164/tiny
  bound_nonneg := by norm_num [tiny]
  bounded := fun p ↦ (pi_norm_le_iff_of_nonneg (by norm_num [tiny] : (0:ℝ) ≤ 164/tiny)).mpr fun i ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (returned_bounds taught p i).1]
    exact (returned_bounds taught p i).2
  nonnegative := fun p i ↦ (returned_bounds taught p i).1

def calendar : A595Carried.EpisodeCalendar := ⟨1,0,100,10⟩
def horizon : ℝ≥0 := 111

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (taught : Bool) : StateExperiment Ω 8 2 Unit Unit Coord :=
  A595Carried.episodeExperiment sourceMind (admission sourceData source_admissible) B hB (program taught)
    (fun _ i hi ↦ by change i∉sourceData.sensed at hi;simp [sourceData,TaskPreparations.data] at hi)
    initial calendar (fun _ ↦ tiny^2) (fun _ ↦ sq_pos_of_pos tiny_pos) (by
      intro z _ c
      exact table_amplitude links 0 activities checkingTrace tinyQ (2*tinyQ) (4/25) 20
        (fun i ↦ i==3 || i==4) source_admissible z c)

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (taught : Bool)

theorem actual_initial (z : Ω) : ((experiment B hB taught).supportHistory z).state 0=initial.val :=
  physicalGlobal_state_zero _

theorem actual_return {z : Ω} (hz : (experiment B hB taught).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 111) :
    let G := (experiment B hB taught).supportHistory z
    G.input t=returned taught (t,actionPast t (nativeActionHistory (G.native horizon false))) := by
  dsimp only
  let G := (experiment B hB taught).supportHistory z
  rw [physicalGlobal_input_eq G horizon t ht]
  change G.read (max t 0) (actionPast (max t 0) ((G.toFinite horizon).coupledHistory false).val)=_
  rw [max_eq_left ht.1,A595Carried.finite_history_native]
  change (if (experiment B hB taught).own.data.toPhysicalNoiseData.Good z then
    returned taught (t,actionPast t (nativeActionHistory (G.native horizon false))) else 0)=_
  simp only [hz,ite_true]
  rfl

end
end MindFormal.A640Arithmetic.History
