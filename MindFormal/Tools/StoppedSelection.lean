import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
set_option linter.style.header false

namespace MindFormal
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Choosing a later stopping time by a countable observation known at
the entering stopping time preserves the stopping property. -/
theorem stoppingTime_selected {Ω D : Type*} [MeasurableSpace Ω]
    [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {T : Type*} [Preorder T] (F : Filtration T ‹MeasurableSpace Ω›)
    {τ : Ω → WithTop T} (hτ : IsStoppingTime F τ) (σ : D → Ω → WithTop T)
    (hσ : ∀ d, IsStoppingTime F (σ d)) (after : ∀ d ω, τ ω ≤ σ d ω)
    (choice : Ω → D) (hc : Measurable[hτ.measurableSpace] choice) :
    IsStoppingTime F (fun ω ↦ σ (choice ω) ω) := by
  intro t
  have he : {ω | σ (choice ω) ω ≤ (t : WithTop T)} = ⋃ d,
      (({ω | choice ω = d} ∩ {ω | τ ω ≤ (t : WithTop T)}) ∩
        {ω | σ d ω ≤ (t : WithTop T)}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨choice ω, ⟨rfl, (after _ ω).trans h⟩, h⟩
    · rintro ⟨d, ⟨hd, _⟩, ht⟩
      simpa only [hd] using ht
  rw [he]
  apply MeasurableSet.iUnion
  intro d
  have hd : MeasurableSet[hτ.measurableSpace] {ω | choice ω = d} :=
    hc (measurableSet_singleton d)
  exact (hd.2 t).inter (hσ d t)

/-- A nonnegative time known at an entering stopping time is itself
stopping when it is no earlier than entry. In particular this covers an
idle length read at entry, without discretizing the length. -/
theorem stoppingTime_known {Ω : Type*} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) {τ σ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hσ : Measurable[hτ.measurableSpace] σ) (after : ∀ ω, τ ω ≤ σ ω) :
    IsStoppingTime F (fun ω ↦ (σ ω : WithTop ℝ≥0)) := by
  intro t
  have hm : MeasurableSet[hτ.measurableSpace] {ω | σ ω ≤ t} :=
    measurableSet_le hσ measurable_const
  convert hm.2 t using 1
  ext ω
  simp only [mem_ofPred_eq, mem_inter_iff, WithTop.coe_le_coe]
  exact ⟨fun h ↦ ⟨h, (after ω).trans h⟩, fun h ↦ h.1⟩

end MindFormal
