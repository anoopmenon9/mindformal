import MindFormal.Example.Coholding.SourceEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: build the admitted own-noise source experiments from their
finite primitives, constant received inputs and prescribed physical starts. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def rowLoading (e : ℝ) : Coord → ℝ
  | .inr (.inr (.inr _)) => 0
  | _ => e

theorem squared_row (joint : Bool) (e : ℝ) (z : InstanceArguments 3 1 Unit Unit) (c : Coord) :
    (∑ j, ((mind joint epsilon epsilon_positive epsilon_admissible e).amplitude z c j)^2) =
      (rowLoading e c)^2 := by
  rcases c with ij | (i | (iba | il)) <;>
    simp [mind,RationalMind.toInstance,data,CoholdingExample.rationalLoading,rowLoading,
      apply_ite]

theorem fixed_input_norm (joint : Bool) : ‖sourceInput joint epsilon‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  have hh := input_bounds joint (show (epsilon : ℝ) ∈ Icc (0 : ℝ) (1/1000000) by
    norm_num [epsilon]) i
  rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact hh.2.trans (by norm_num [epsilon])

variable {Ω : Type*} [MeasurableSpace Ω]

def world (joint : Bool) (e : ℝ) (G : EquationGround Ω Sources) :
    ConstructedWorld (mind joint epsilon epsilon_positive epsilon_admissible e) G where
  world := fun _ _ _ ↦ sourceInput joint epsilon
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨1,by norm_num,fun _ _ ↦ fixed_input_norm joint⟩ }
  nonnegative := fun _ _ _ _ _ i ↦
    (input_bounds joint (by norm_num [epsilon]) i).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    fin_cases i <;> simp [mind,RationalMind.toInstance,data] at hi ⊢
    rfl

def experiment (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    StateExperiment Ω 3 1 Unit Unit Sources where
  mind := mind joint epsilon epsilon_positive epsilon_admissible e
  admission := admitted joint epsilon epsilon_positive epsilon_admissible he
  ground := G
  completed := hG
  world := world joint e G
  start := ⟨fun _ ↦ start joint epsilon,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := horizon epsilon epsilon_positive.le
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ e
  bound_pos := fun _ ↦ he
  amp_bound := by
    intro c z _ _ _
    rw [squared_row]
    rcases c with ij | (i | (iba | il)) <;> simp only [rowLoading,le_refl,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg e

theorem actual_input (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (hω : (experiment joint e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : 0 ≤ t) :
    ((experiment joint e he G hG).supportHistory ω).input t = sourceInput joint epsilon := by
  simp only [PhysicalGlobalData.input,PhysicalNoiseData.globalData,hω,ite_true,max_eq_left ht]
  rfl

theorem stream_measurable (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    MeasurableSet {ω | (experiment joint e he G hG).own.data.toPhysicalNoiseData.Good ω} :=
  ((experiment joint e he G hG).own.data.toPhysicalNoiseData.filtration.le 0) _
    (physicalBrownian_good_measurable _)

theorem stream_mass (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    G.μ.real {ω | (experiment joint e he G hG).own.data.toPhysicalNoiseData.Good ω} = 1 := by
  let S := (experiment joint e he G hG).own.data.toPhysicalNoiseData
  have : IsProbabilityMeasure S.μ := G.probability
  change S.μ.real {ω | S.Good ω} = 1
  rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
  simp

end
end MindFormal.CoholdingSource
