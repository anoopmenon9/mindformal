import MindFormal.Run.A699Shared.ActivityRecord
import Mathlib.MeasureTheory.Measure.Real
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

theorem firstLabelBy_mono (a : A) {S T : ℝ≥0} (hST : S ≤ T) (i : Fin (N a)) :
    firstLabelBy r a S i ⊆ firstLabelBy r a T i := by
  intro ω hω
  have he := congrArg (fun h : ClockHistories (N a) ↦ (h false).val.val 0)
    (r.records_prefix hST ω a)
  change ((r.records S ω a false).val.val 0).2 = Sum.inl i at hω
  rw [he] at hω
  change ((censorHistory S (r.records T ω a false).val).val 0).2 = Sum.inl i at hω
  rw [censorHistory_val] at hω
  split_ifs at hω
  · exact hω
  · simp only [emptyActionSlot, reduceCtorEq] at hω

theorem firstLabelBy_subset (a : A) (H : ℝ≥0) (i : Fin (N a)) :
    firstLabelBy r a H i ⊆ firstLabel r a i := by
  intro ω hω
  exact mem_iUnion.mpr ⟨⌈H⌉₊, firstLabelBy_mono r a (Nat.le_ceil H) i hω⟩

theorem firstLabel_compatible (a : A) (H : ℝ≥0) (ω : Ω) (i j : Fin (N a))
    (hi : ω ∈ firstLabel r a i) (hj : ω ∈ firstLabelBy r a H j) : i = j := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hi
  have hki := firstLabelBy_mono r a (le_max_left (k : ℝ≥0) H) i hk
  have hHj := firstLabelBy_mono r a (le_max_right (k : ℝ≥0) H) j hj
  exact Sum.inl.inj (hki.symm.trans hHj)

def firstRecordedBy (a : A) (H : ℝ≥0) : Set Ω :=
  {ω | ∃ j, ω ∈ firstLabelBy r a H j}

theorem firstRecordedBy_measurable (a : A) (H : ℝ≥0) :
    MeasurableSet (firstRecordedBy r a H) := by
  change MeasurableSet {ω | ∃ j, ω ∈ firstLabelBy r a H j}
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun j ↦ firstLabelBy_measurable r a H j

theorem firstLabel_tail_subset (a : A) (H : ℝ≥0) (i : Fin (N a)) :
    firstLabel r a i ⊆ firstLabelBy r a H i ∪ (firstRecordedBy r a H)ᶜ := by
  intro ω hi
  by_cases hr : ω ∈ firstRecordedBy r a H
  · obtain ⟨j, hj⟩ := hr
    have he := firstLabel_compatible r a H ω i j hi hj
    exact Or.inl (he ▸ hj)
  · exact Or.inr hr

variable [IsProbabilityMeasure μ]

/-- Tail error for the actual uncensored native first label. The only
discarded paths are those with no first record by the chosen deadline. -/
theorem firstLabel_tail_bound (a : A) (H : ℝ≥0) (i : Fin (N a)) :
    μ.real (firstLabelBy r a H i) ≤ μ.real (firstLabel r a i) ∧
    μ.real (firstLabel r a i) ≤ μ.real (firstLabelBy r a H i) +
      1 - μ.real (firstRecordedBy r a H) := by
  refine ⟨measureReal_mono (firstLabelBy_subset r a H i), ?_⟩
  have hh := (measureReal_mono (μ := μ) (firstLabel_tail_subset r a H i)).trans
    (measureReal_union_le (μ := μ) _ _)
  have hc := probReal_add_probReal_compl (μ := μ) (firstRecordedBy_measurable r a H)
  linarith

end
end MindFormal.A699Shared
