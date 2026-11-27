import MindFormal.Example.CompanionExchange.MeanSupportPresence
import MindFormal.Tools.CompanionExchange.SourceCode

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Coord → ℝ≥0 → Ω → ℝ}

def originalValues (hB : BrownianFiltration μ ℱ B) (ω : Ω) :
    Fin 2 → C(ℝ≥0, ℝ) := fun d ↦ sourceCode hB (valueIndex d) ω

omit [IsProbabilityMeasure μ] in
theorem originalValues_measurable (hB : BrownianFiltration μ ℱ B) :
    Measurable (originalValues hB) :=
  Measurable.of_eval fun d ↦ sourceCode_measurable hB (valueIndex d)

theorem valueIndex_injective : Function.Injective valueIndex := by
  intro i j hij
  simpa only [valueIndex, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
    true_and, and_true] using hij

omit [IsProbabilityMeasure μ] in
theorem originalValues_iIndep (hB : BrownianFiltration μ ℱ B) :
    iIndepFun (fun d ω ↦ originalValues hB ω d) μ :=
  iIndepFun.precomp valueIndex_injective (sourceCode_iIndep hB)

omit [IsProbabilityMeasure μ] in
/-- The entire original W/x source bank is independent of the entire
private value bank, before evaluating a path, an event, or a horizon. -/
theorem subsystem_values_independent (hB : BrownianFiltration μ ℱ B) :
    IndepFun (originalSubsystem hB) (originalValues hB) μ := by
  let S : Finset Coord := {subsystemIndex 0, subsystemIndex 1}
  let T : Finset Coord := {valueIndex 0, valueIndex 1}
  have hd : Disjoint S T := by
    simp [S, T, Finset.disjoint_left, subsystemIndex, valueIndex]
  have hS (i : Fin 2) : subsystemIndex i ∈ S := by
    fin_cases i <;> simp [S]
  have hT (i : Fin 2) : valueIndex i ∈ T := by
    fin_cases i <;> simp [T]
  have hi := (sourceCode_iIndep hB).indepFun_finset S T hd (sourceCode_measurable hB)
  let f : (S → C(ℝ≥0, ℝ)) → SubsystemBank := fun w i ↦ w ⟨subsystemIndex i,hS i⟩
  let g : (T → C(ℝ≥0, ℝ)) → Fin 2 → C(ℝ≥0, ℝ) := fun w i ↦ w ⟨valueIndex i,hT i⟩
  exact hi.comp (show Measurable f from Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (show Measurable g from Measurable.of_eval fun _ ↦ measurable_pi_apply _)

theorem valueGround (hB : BrownianFiltration μ ℱ B) (d : Fin 2) :
    BrownianFiltration μ ℱ (fun _ : Unit ↦ B (valueIndex d)) :=
  CompanionNativeSupport.one_source_ground hB (valueIndex d)

theorem valueCode_original (hB : BrownianFiltration μ ℱ B) (d : Fin 2) :
    brownianCode (valueGround hB d) =ᵐ[μ] fun ω ↦ originalValues hB ω d := by
  filter_upwards [(hB.brownian (valueIndex d)).mk_ae_forall_eq,
    ((valueGround hB d).brownian ()).mk_ae_forall_eq] with ω h0 h1
  ext t
  exact (h1 t).trans (h0 t).symm

theorem presence_value_independent (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (d : Fin 2) :
    IndepFun (fun ω ↦ closedPresence H (originalSubsystem hB ω))
      (brownianCode (valueGround hB d)) μ := by
  have hi := (subsystem_values_independent hB).comp (closedPresence_measurable H)
    (measurable_pi_apply d)
  exact hi.congr (.of_forall fun _ ↦ rfl) (valueCode_original hB d).symm

end
end MindFormal.CompanionExchange.MeanSupport
