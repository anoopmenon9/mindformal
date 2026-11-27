import MindFormal.Run.SupportRecords
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite family pays its full failure allowances without independence. -/
theorem finite_intersection_mass {A : Type*} [Fintype A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : A → Set Ω)
    (hm : ∀ a, MeasurableSet (good a)) (failure : A → ℝ)
    (hp : ∀ a, 1-failure a ≤ μ.real (good a)) :
    1-∑ a,failure a ≤ μ.real (⋂ a,good a) := by
  have hc (a : A) : μ.real (good a)ᶜ ≤ failure a := by
    have hh := probReal_add_probReal_compl (μ:=μ) (hm a)
    linarith [hp a]
  have hu := (measureReal_iUnion_fintype_le (μ:=μ) (fun a ↦ (good a)ᶜ)).trans
    (Finset.sum_le_sum fun a _ ↦ hc a)
  have hm' : MeasurableSet (⋂ a,good a) := MeasurableSet.iInter hm
  rw [← compl_iInter] at hu
  have hh := probReal_add_probReal_compl (μ:=μ) hm'
  linarith

end
end MindFormal.ReasoningPreparations
