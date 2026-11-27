import MindFormal.Example.A695LearningValue.MeanPrimitives
import MindFormal.Run.ConstantAdapter

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory A595Carried
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The first actual action changes only the nonprimary delivery.
Both primary delivery rates remain the same positive constants. -/
def input (p : ℝ × FiniteActionHistory (Fin 4)) : Fin 4 → ℝ :=
  ![2+(if (p.2.val 0).2=Sum.inl 0 then 1 else 0),
    2+(if (p.2.val 0).2=Sum.inl 1 then 1 else 0),1/10,1/10]

theorem input_bounds (p : ℝ × FiniteActionHistory (Fin 4)) (i : Fin 4) :
    input p i ∈ Icc (0 : ℝ) 3 := by
  fin_cases i <;> dsimp [input] <;> (first | split_ifs | skip) <;> norm_num

theorem input_measurable : Measurable input := by
  have hm : Measurable (fun p : ℝ × FiniteActionHistory (Fin 4) ↦ (p.2.val 0).2) :=
    measurable_snd.comp ((measurable_pi_apply 0).comp
      (measurable_subtype_coe.comp measurable_snd))
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_const.add (Measurable.ite
      (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const)
  · exact measurable_const.add (Measurable.ite
      (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const)
  · exact measurable_const
  · exact measurable_const

def program : InputProgram 4 where
  read := input
  measurable := input_measurable
  bound := 3
  bound_nonneg := by norm_num
  bounded := fun p ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (input_bounds p i).1]
    exact (input_bounds p i).2
  nonnegative := fun p i ↦ (input_bounds p i).1

variable {Ω : Type*} [MeasurableSpace Ω]

def nativeData {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (side : Bool) :
    ConstantAmplitudeData Ω 4 2 Unit Unit Sources :=
  admittedConstantData (mind noise) (admitted hn) (constantNoise noise) B hB
    (program.world (mind noise) B (fun _ i hi ↦ False.elim (hi (Finset.mem_univ i))))
    ⟨fun _ ↦ start side,measurable_const⟩

def native {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side : Bool) (ω : Ω) : PhysicalGlobalData 4 2 Unit Unit :=
  (nativeData hn B hB side).toPhysicalNoiseData.globalData ω

theorem native_zero {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side : Bool) (ω : Ω) : (native hn B hB side ω).state 0=(start side).val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem native_fields {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (side : Bool) :
    ∀ᵐ ω ∂B.μ,
      (∀ t c,(native hn B hB side ω).driver t c =
        if traceRow c then 0 else
          noise*B.brownian (A630GameLearning.Source.originalSource c) t ω) ∧
      (∀ t h,(native hn B hB side ω).read t h=input (t,h)) := by
  filter_upwards [physicalBrownian_global_identification
    (nativeData hn B hB side).toPhysicalNoiseData] with ω hω
  refine ⟨?_,hω.2.1⟩
  intro t c
  have hd : (native hn B hB side ω).driver t =
      (nativeData hn B hB side).toPhysicalNoiseData.driver.path t ω := hω.1 t
  rw [hd]
  exact original_loading noise c (fun j ↦ B.brownian j t ω)

end
end MindFormal.A695LearningValue.NativeMean
