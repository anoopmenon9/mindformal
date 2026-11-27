import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n M : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- FF1's finite external switch read is a measurable function of actual
native binary-answer slots. The external amount/decoding rule may return
a censored marker for absent, nonbinary or unbracketed answers. This instantiates the
existing supportRecord; it introduces no instrument or record interface. -/
theorem inferred_from_native (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    {Z : Type*} [MeasurableSpace Z]
    (slot : Fin M → ℕ) (amount : Fin M → ℝ)
    (decode : (Fin M → ℝ) → (Fin M → Fin N ⊕ Unit) → Z) :
    Measurable (fun ω ↦ decode amount (fun j ↦ (E.supportRecord H false (slot j) ω).2)) ∧
    ∀ ω,
      decode amount (fun j ↦ (E.supportRecord H false (slot j) ω).2) =
      decode amount (fun j ↦ (((E.supportHistory ω).native H false).search (slot j)).event.elim
        (Sum.inr ()) (fun p ↦ Sum.inl p.2)) := by
  constructor
  · exact (measurable_of_countable (decode amount)).comp (Measurable.of_eval fun j ↦
      (E.support_record_measurable H false (slot j)).snd)
  · intro ω
    congr 1
    funext j
    rw [E.support_record_eq]
    cases (((E.supportHistory ω).native H false).search (slot j)).event <;> rfl

end
end MindFormal.DescribedChoice
