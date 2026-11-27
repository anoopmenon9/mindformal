import MindFormal.Example.RetellingSeparation.NativeScores
set_option linter.style.header false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two measurements are the actual native V records, with the fixed
forward/reverse confidence scoring used throughout the construction. -/
structure NativeAnswers (E : StateExperiment Ω 15 1 Unit Unit Sources) (ω : Ω)
    (answer : Contents) : Prop where
  question : (((E.supportHistory ω).native horizon false).search 1).event=some (100,answer)
  first : (((E.supportHistory ω).native horizon false).search 2).event=some (200,highOne)
  second : (((E.supportHistory ω).native horizon false).search 3).event=some (300,highTwo)
  scores : ∀ second,scoredConfidence second
    ((E.supportRecord horizon false (ratingIndex second) ω).2)=7

theorem native_answers (E : StateExperiment Ω 15 1 Unit Unit Sources) (ω : Ω) (a : Contents)
    (h1 : (((E.supportHistory ω).native horizon false).search 1).event = some (100, a))
    (h2 : (((E.supportHistory ω).native horizon false).search 2).event = some (200, highOne))
    (h3 : (((E.supportHistory ω).native horizon false).search 3).event = some (300, highTwo)) :
    NativeAnswers E ω a := by
  refine ⟨h1,h2,h3,?_⟩
  intro second
  have he : E.supportRecord horizon false (ratingIndex second) ω=
      (ratingTime second,Sum.inl (ratingHigh second)) := by
    apply (E.support_record_event_iff horizon false (ratingIndex second) ω
      (ratingTime second) (ratingHigh second)).mpr
    cases second
    · exact h2
    · exact h3
  rw [he]
  exact scoredConfidence_high second
end
end MindFormal.RetellingSeparation
