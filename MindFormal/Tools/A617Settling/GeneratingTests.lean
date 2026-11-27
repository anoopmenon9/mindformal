import Mathlib
set_option linter.style.header false

/-! A countable determining family for the complete standard state space. -/
namespace MindFormal.A617Settling.ErgodicComponents
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable Classical.decEq
variable (S : Type*) [m : MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]

def testSet (F : Finset ℕ) : Set S :=
  ⋂ n ∈ F, MeasurableSpace.natGeneratingSequence S n

theorem testSet_measurable (F : Finset ℕ) : MeasurableSet (testSet S F) :=
  Finset.measurableSet_biInter F fun n _ ↦ MeasurableSpace.measurableSet_natGeneratingSequence n

theorem testSet_pi : IsPiSystem (range (testSet S)) := by
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
  refine ⟨F ∪ G, ?_⟩
  ext x
  simp [testSet, or_imp, forall_and]

theorem testSet_generates : MeasurableSpace.generateFrom (range (testSet S)) = m := by
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨F, rfl⟩; exact testSet_measurable S F)
  · apply (MeasurableSpace.generateFrom_natGeneratingSequence S).symm.trans_le
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨n, rfl⟩
    exact ⟨{n}, by simp [testSet]⟩

def test (F : Finset ℕ) : S → ℝ := (testSet S F).indicator (fun _ ↦ 1)

theorem test_measurable (F : Finset ℕ) : Measurable (test S F) :=
  measurable_const.indicator (testSet_measurable S F)

theorem test_bound (F : Finset ℕ) (x : S) : |test S F x| ≤ 1 := by
  by_cases hx : x ∈ testSet S F <;> simp [test, hx]

theorem measure_eq_of_test_integrals {μ ν : Measure S} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ F, (∫ x, test S F x ∂μ) = ∫ x, test S F x ∂ν) : μ = ν := by
  apply ext_of_generate_finite (range (testSet S)) (testSet_generates S).symm (testSet_pi S)
  · rintro E ⟨F, rfl⟩
    have hh := h F
    change (∫ x, (testSet S F).indicator (1 : S → ℝ) x ∂μ) =
      ∫ x, (testSet S F).indicator (1 : S → ℝ) x ∂ν at hh
    rw [integral_indicator_one (testSet_measurable S F),
      integral_indicator_one (testSet_measurable S F)] at hh
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp hh
  · simp

end
end MindFormal.A617Settling.ErgodicComponents
