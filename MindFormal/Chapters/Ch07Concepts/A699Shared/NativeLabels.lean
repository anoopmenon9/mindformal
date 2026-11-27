import MindFormal.Chapters.Ch07Concepts.ConceptRuns
import MindFormal.Example.A699Shared.QuietClocks
import MindFormal.Example.AstraCarried.BatteryReads
import MindFormal.Tools.A699Shared.PastConfidence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal ENNReal BigOperators
variable {I : Type*} [LinearOrder I] [Finite I]

/-- The source's exclusive first label, including its missing record and
the fixed priority on ties. An entering aware label is read at time zero. -/
def nativeFirstLabel (τ : I → ℝ≥0∞) (H : ℝ≥0∞) : Option I :=
  (firstRecord some none τ H).1

omit [Finite I] in
theorem nativeFirstLabel_some (τ : I → ℝ≥0∞) (H : ℝ≥0∞) (i : I) :
    nativeFirstLabel τ H = some i ↔ exclusiveFirst τ H i := by
  classical
  by_cases h : ∃ j, exclusiveFirst τ H j
  · unfold nativeFirstLabel
    rw [firstRecord_of_exclusive some none τ H h.choose_spec]
    simp only [Option.some.injEq]
    exact ⟨fun hi ↦ hi ▸ h.choose_spec,
      fun hi ↦ exclusiveFirst_unique τ H h.choose_spec hi⟩
  · simp only [nativeFirstLabel,firstRecord,h,dite_false]
    constructor
    · intro hh; cases hh
    · intro hi; exact (h ⟨i,hi⟩).elim

theorem nativeFirstLabel_none (τ : I → ℝ≥0∞) (H : ℝ≥0∞) :
    nativeFirstLabel τ H = none ↔ ¬ ∃ i, τ i ≤ H := by
  classical
  by_cases h : ∃ j, exclusiveFirst τ H j
  · rw [show nativeFirstLabel τ H = some h.choose from
      (nativeFirstLabel_some τ H h.choose).mpr h.choose_spec]
    simp only [Option.some_ne_none,false_iff,not_not]
    exact (exists_exclusiveFirst_iff τ H).mp h
  · rw [← exists_exclusiveFirst_iff]
    simp [nativeFirstLabel,firstRecord,h]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem nativeFirstLabel_measurable (τ : I → Ω → ℝ≥0∞) (hm : ∀ i, Measurable (τ i))
    (H : ℝ≥0∞) [MeasurableSpace (Option I)] :
    Measurable (fun ω ↦ nativeFirstLabel (fun i ↦ τ i ω) H) := by
  apply measurable_to_countable'
  intro i
  cases i with
  | none =>
    have h := MeasurableSet.iUnion fun i ↦ measurableSet_le (hm i)
      (measurable_const : Measurable (fun _ : Ω ↦ H))
    convert h.compl using 1
    ext ω
    simp [nativeFirstLabel_none]
  | some i =>
    simpa only [preimage,mem_singleton_iff,nativeFirstLabel_some] using
      measurableSet_exclusiveFirst τ hm H i

omit [Finite I] in
/-- A native battery with one hit and every rival absent protects the
exclusive first label from the start of its physical pulse. -/
theorem read_protects_label {N : ℕ} {J : Type*} [Fintype J]
    (E : StateExperiment Ω N 1 Unit Unit J) (c : ℝ) (H : ℝ≥0) (α : ℝ)
    (concept : I → Fin N) (i : I) (ω : Ω)
    (hhit : ω ∈ arrival E c H α (concept i))
    (hmiss : ∀ j, j ≠ i → ω ∉ arrival E c H α (concept j)) :
    nativeFirstLabel (selectedClocks concept H α (stateWindow E c H ω)) H = some i := by
  apply (nativeFirstLabel_some _ _ i).mpr
  have hi : selectedClocks concept H α (stateWindow E c H ω) i ≤ H :=
    (compactFirstHit_horizon_iff _ _ _).mpr hhit
  refine ⟨hi,fun j hj ↦ Or.inl (hi.trans_lt ?_)⟩
  apply lt_of_not_ge
  intro hh
  exact hmiss j hj ((compactFirstHit_horizon_iff _ _ _).mp hh)

end
end MindFormal.A699Shared
