import MindFormal.Example.TaskPreparations.NativeActs
import MindFormal.Chapters.Ch18.FourReads
set_option linter.style.header false

/-! Identification of the existing first-mark law with its retained record label. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem first_mark_label {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : StateExperiment Ω N 2 Unit Unit (Coord N)) (H : ℝ≥0) (ω : Ω) (i : Fin N) :
    FourReads.firstMark (fun k ↦ E.supportRecord H false k ω) = some i ↔
      (E.supportRecord H false 0 ω).2 = Sum.inl i := by
  unfold FourReads.firstMark
  cases h : (E.supportRecord H false 0 ω).2 <;> simp

theorem first_law_record {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : StateExperiment Ω N 2 Unit Unit (Coord N)) (H : ℝ≥0) (i : Fin N) :
    (FourReads.firstLaw E H).mass (some i) =
      E.ground.μ.real {ω | (E.supportRecord H false 0 ω).2 = Sum.inl i} := by
  simp only [FourReads.firstLaw_actual, first_mark_label]

end
end MindFormal.TaskPreparations
