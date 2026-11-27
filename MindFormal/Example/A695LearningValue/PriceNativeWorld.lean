import MindFormal.Example.A695LearningValue.PricePulseBudget
import MindFormal.Example.A695LearningValue.PricePreparation
import MindFormal.Run.A695LearningValue.NativeWindow
import MindFormal.Tools.DeterministicBrownianShift.ConditionalTube

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory A595Carried AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def nativeInput (information priced : Bool) (view : Fin 2) (t : ℝ) : Fin 7 → ℝ :=
  if t ≤ 8 then input true priced 0 t
  else if t ≤ 8+pulseLength then pulseReceived information priced view (t-8)
  else queryInput information priced view

theorem nativeInput_measurable (information priced : Bool) (view : Fin 2) :
    Measurable (nativeInput information priced view) := by
  exact Measurable.ite measurableSet_Iic (input_measurable true priced 0)
    (Measurable.ite measurableSet_Iic
      ((pulseReceived_measurable information priced view).comp
        (measurable_id.sub_const 8)) measurable_const)

theorem nativeInput_bounds (information priced : Bool) (view : Fin 2) (t : ℝ) (i : Fin 7) :
    nativeInput information priced view t i ∈ Icc (0:ℝ) 20 := by
  unfold nativeInput
  split_ifs
  · exact ⟨(input_bounds true priced 0 t i).1,(input_bounds true priced 0 t i).2.trans
      (by norm_num)⟩
  · exact pulseReceived_bounds information priced view (t-8) i
  · unfold queryInput
    split_ifs <;> norm_num

theorem nativeInput_norm (information priced : Bool) (view : Fin 2) (t : ℝ) :
    ‖nativeInput information priced view t‖ ≤ 20 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (nativeInput_bounds information priced view t i).1]
  exact (nativeInput_bounds information priced view t i).2

def nativeProgram (information priced : Bool) (view : Fin 2) : InputProgram 7 where
  read p := nativeInput information priced view p.1
  measurable := (nativeInput_measurable information priced view).comp measurable_fst
  bound := 20
  bound_nonneg := by norm_num
  bounded p := nativeInput_norm information priced view p.1
  nonnegative p i := (nativeInput_bounds information priced view p.1 i).1

def slowConstant (information : Bool) (s : ℚ) (hs : 0 < s) (noise : ℝ) :
    ConstantInstanceNoise (slowMind information s hs noise) :=
  ⟨fun c j ↦ noise*data.loading c j,fun _ ↦ by cases information <;> rfl⟩

theorem slow_quiet (information : Bool) {s : ℚ} (hs : 0 < s) (noise : ℝ)
    (X : PhysicalState 7 2 Unit Unit) (c : Bool) (i : Fin 7) :
    (slowMind information s hs noise).reads.guards c X i < 0 := by
  cases information <;> cases c
  all_goals simp [slowMind,slowData,withDrive,RationalMind.toInstance,data,informationData,
    PhysicalNativeReads.guards,RationalMind.readMap,linearRead_apply,physicalReadState]

variable {Ω : Type*} [MeasurableSpace Ω]

def nativeExperiment (information priced : Bool) (view : Fin 2) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : AdmittedExperiment Ω 7 2 Unit Unit Sources where
  mind := slowMind information s hs noise
  admission := slow_admitted information hs hn
  constant := slowConstant information s hs noise
  ground := G
  completed := hG
  world := (nativeProgram information priced view).world (slowMind information s hs noise) G (by
    intro p i hi
    exfalso
    apply hi
    cases information <;> exact Finset.mem_univ i)
  start := ⟨fun _ ↦ ⟨0,by constructor <;> intros <;> exact le_rfl⟩,measurable_const⟩

def nativeGlobal (information priced : Bool) (view : Fin 2) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) :=
  (nativeExperiment information priced view hs hn G hG).data.toPhysicalNoiseData.globalData ω

theorem native_actual_input (information priced : Bool) (view : Fin 2) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (nativeExperiment information priced view hs hn G hG).data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    (nativeGlobal information priced view hs hn G hG ω).input t=
      nativeInput information priced view t := by
  have hh := constructed_input_formula
    (nativeExperiment information priced view hs hn G hG).data.toPhysicalNoiseData ⟨t,ht⟩ ω
  rw [ite_eq_left hg] at hh
  exact hh

theorem native_global_drift (information priced : Bool) (view : Fin 2) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (nativeGlobal information priced view hs hn G hG ω).data=slowDrift information s := by
  exact slow_mind_drift information hs noise

theorem native_global_quiet (information priced : Bool) (view : Fin 2) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) (c : Bool) :
    ∀ m,
      (((nativeGlobal information priced view hs hn G hG ω).native H c).search m).event=none := by
  apply native_schedule_quiet
  intro t ht _ i
  exact slow_quiet information hs noise _ c i

theorem native_global_pulse (information priced : Bool) (view : Fin 2) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    (nativeGlobal information priced view hs hn G hG ω).pulse t=heldMode none := by
  let H : ℝ≥0 := ⟨t+1,by linarith⟩
  have hh := native_schedule_quiet_pulse
    ((nativeGlobal information priced view hs hn G hG ω).native H true)
    (native_global_quiet information priced view hs hn G hG ω H true) t
  have he : (nativeGlobal information priced view hs hn G hG ω).pulse t =
      nativeFocusPulse ((nativeGlobal information priced view hs hn G hG ω).native H true) t := by
    funext i
    exact physicalGlobal_native_focus_field _ H t ⟨ht,by change t ≤ t+1; linarith⟩ i
  rw [he]
  exact hh

end
end MindFormal.A695LearningValue.Price
