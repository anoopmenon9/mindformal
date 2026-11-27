import MindFormal.Example.A695LearningValue.PriceGeometry
import MindFormal.Run.A595Carried.Episodes

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory A595Carried
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Goods and the two primary inputs have identical training calendars.
Price is a separate positive input in the priced presentation. Query views
are physical inputs, and the diagnostic grouping query has no price input. -/
def input (information priced : Bool) (view : Fin 2) (t : ℝ) (i : Fin 7) : ℝ :=
  if t ≤ 8 then
    if i=5 ∨ i=6 then 1/1000000
    else if i=0 ∨ i=1 then 1/100
    else if priced ∧ i=hub then epsilon else 0
  else queryInput information priced view i

theorem input_measurable (information priced : Bool) (view : Fin 2) :
    Measurable (input information priced view) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem input_bounds (information priced : Bool) (view : Fin 2) (t : ℝ) (i : Fin 7) :
    input information priced view t i ∈ Icc (0 : ℝ) 1 := by
  unfold input queryInput epsilon
  split_ifs <;> norm_num

theorem input_norm (information priced : Bool) (view : Fin 2) (t : ℝ) :
    ‖input information priced view t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (input_bounds information priced view t i).1]
  exact (input_bounds information priced view t i).2

def program (information priced : Bool) (view : Fin 2) : InputProgram 7 where
  read p := input information priced view p.1
  measurable := (input_measurable information priced view).comp measurable_fst
  bound := 1
  bound_nonneg := by norm_num
  bounded p := input_norm information priced view p.1
  nonnegative p i := (input_bounds information priced view p.1 i).1

variable {Ω : Type*} [MeasurableSpace Ω]

def experiment (information priced : Bool) (view : Fin 2) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 7 2 Unit Unit Sources where
  mind := mind information noise
  admission := admitted information hn
  constant := constant information noise
  ground := G
  completed := hG
  world := (program information priced view).world (mind information noise) G (by
    intro p i hi
    exfalso
    apply hi
    cases information <;> exact Finset.mem_univ i)
  start := ⟨fun _ ↦ ⟨0,by constructor <;> intros <;> exact le_rfl⟩,measurable_const⟩

def global (information priced : Bool) (view : Fin 2) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :=
  (experiment information priced view hn G hG).data.toPhysicalNoiseData.globalData ω

theorem actual_input (information priced : Bool) (view : Fin 2) {noise : ℝ}
    (hn : 0 < noise) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (hg : (experiment information priced view hn G hG).data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    (global information priced view hn G hG ω).input t=input information priced view t := by
  have hh := constructed_input_formula
    (experiment information priced view hn G hG).data.toPhysicalNoiseData ⟨t,ht⟩ ω
  rw [ite_eq_left hg] at hh
  exact hh

theorem global_drift (information priced : Bool) (view : Fin 2) {noise : ℝ}
    (hn : 0 < noise) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) : (global information priced view hn G hG ω).data = drift information := by
  dsimp [global,PhysicalNoiseData.globalData]
  exact mind_drift information noise

theorem global_quiet (information priced : Bool) (view : Fin 2) {noise : ℝ}
    (hn : 0 < noise) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (H : ℝ≥0) (c : Bool) :
    ∀ m, ((((global information priced view hn G hG ω).native H c).search m).event)=none := by
  apply native_schedule_quiet
  intro t ht _ i
  change (mind information noise).reads.guards c _ i < 0
  exact quiet information noise _ c i

theorem global_pulse (information priced : Bool) (view : Fin 2) {noise : ℝ}
    (hn : 0 < noise) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    (global information priced view hn G hG ω).pulse t=heldMode none := by
  let H : ℝ≥0 := ⟨t+1,by linarith⟩
  have hh := native_schedule_quiet_pulse
    ((global information priced view hn G hG ω).native H true)
    (global_quiet information priced view hn G hG ω H true) t
  have he : (global information priced view hn G hG ω).pulse t =
      nativeFocusPulse ((global information priced view hn G hG ω).native H true) t := by
    funext i
    exact physicalGlobal_native_focus_field _ H t ⟨ht,by change t ≤ t+1; linarith⟩ i
  rw [he]
  exact hh

end
end MindFormal.A695LearningValue.Price
