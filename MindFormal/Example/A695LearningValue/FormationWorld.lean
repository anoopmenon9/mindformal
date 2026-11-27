import MindFormal.Example.A695LearningValue.FormationPrimitives
import Mathlib.MeasureTheory.Function.Floor
import MindFormal.Run.A595Carried.Episodes

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev History := FiniteActionHistory (Fin 4)

def phase (t : ℝ) : ℝ := t - 8 * (⌊t/8⌋ : ℤ)
def slot (a t : ℝ) : Prop := phase t ∈ Icc (a-1 / 4) (a+1 / 4)
def nextSlot (t : ℝ) : Prop := t ∈ Icc (1 / 2 : ℝ) (3 / 4)

/-- One infinite received stream, with both primary pulse kinds,
neither-delivery intervals, and recurring joint/singleton read apertures. -/
def input (t : ℝ) : Fin 4 → ℝ :=
  ![if slot 3 t ∨ slot 4 t then 1 / 10 else 0,
    if slot 3 t ∨ slot 5 t then 1 / 10 else 0,
    0,if nextSlot t then 1 / 10000 else 0]

/-- Only the short next slot depends on the first preceding act. The
actual first act is derived below from its strict initial read. -/
def word (t : ℝ) (h : History) : Fin 4 → ℝ :=
  ![input t 0,input t 1,0,
    if nextSlot t then (if (h.val 0).2 = Sum.inl 3 then 1 / 10000 else 1 / 5000) else 0]

theorem phase_measurable : Measurable phase := by
  have hc : Measurable (fun z : ℤ ↦ (z : ℝ)) := measurable_of_countable _
  exact measurable_id.sub ((hc.comp ((measurable_id.div_const 8).floor)).const_mul 8)

theorem slot_measurable (a : ℝ) : MeasurableSet {t | slot a t} :=
  measurableSet_Icc.preimage phase_measurable

theorem nextSlot_measurable : MeasurableSet {t | nextSlot t} := measurableSet_Icc

theorem input_measurable : Measurable input := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact Measurable.ite ((slot_measurable 3).union (slot_measurable 4))
      measurable_const measurable_const
  · exact Measurable.ite ((slot_measurable 3).union (slot_measurable 5))
      measurable_const measurable_const
  · exact measurable_const
  · exact Measurable.ite nextSlot_measurable measurable_const measurable_const

theorem word_measurable : Measurable (fun p : ℝ × History ↦ word p.1 p.2) := by
  have hfirst : Measurable (fun p : ℝ × History ↦ (p.2.val 0).2) :=
    ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)).snd
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact ((measurable_pi_apply 0).comp input_measurable).comp measurable_fst
  · exact ((measurable_pi_apply 1).comp input_measurable).comp measurable_fst
  · exact measurable_const
  · exact Measurable.ite (nextSlot_measurable.preimage measurable_fst)
      (Measurable.ite ((measurableSet_singleton (Sum.inl 3)).preimage hfirst)
        measurable_const measurable_const) measurable_const

theorem input_bounds (t : ℝ) (i : Fin 4) : input t i ∈ Icc (0 : ℝ) (1 / 10) := by
  fin_cases i <;> simp only [input] <;> split_ifs <;> norm_num

theorem word_bounds (t : ℝ) (h : History) (i : Fin 4) :
    word t h i ∈ Icc (0 : ℝ) (1 / 10) := by
  fin_cases i
  · exact input_bounds t 0
  · exact input_bounds t 1
  · norm_num [word]
  · simp only [word]
    split_ifs <;> norm_num

theorem input_norm (t : ℝ) : ‖input t‖ ≤ 1 / 10 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (input_bounds t i).1]
  exact (input_bounds t i).2

theorem word_norm (t : ℝ) (h : History) : ‖word t h‖ ≤ 1 / 10 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (word_bounds t h i).1]
  exact (word_bounds t h i).2

theorem word_first (t : ℝ) (h : History) (hh : (h.val 0).2 = Sum.inl 3) :
    word t h = input t := by
  funext i
  fin_cases i <;> simp [word,input,hh]

variable {Ω : Type*} [MeasurableSpace Ω]

def program : A595Carried.InputProgram 4 where
  read := fun p ↦ word p.1 p.2
  measurable := word_measurable
  bound := 1 / 10
  bound_nonneg := by norm_num
  bounded := fun p ↦ word_norm p.1 p.2
  nonnegative := fun p i ↦ (word_bounds p.1 p.2 i).1

theorem program_supported (p : ℝ × History) (i : Fin 4) (hi : i ∉ mind.sensed) :
    program.read p i=0 := by
  have hi2 : i=2 := by
    change i ∉ ({0,1,3} : Finset (Fin 4)) at hi
    fin_cases i <;> norm_num at hi
    rfl
  subst i
  rfl

def world (G : EquationGround Ω Sources) : ConstructedWorld mind G :=
  program.world mind G program_supported

def experiment (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 4 2 Unit Unit Sources where
  mind := mind
  admission := admitted
  constant := constant
  ground := G
  completed := hG
  world := world G
  start := ⟨fun _ ↦ start,measurable_const⟩

def global (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :=
  (experiment G hG).data.toPhysicalNoiseData.globalData ω

end
end MindFormal.A695LearningValue.Formation
