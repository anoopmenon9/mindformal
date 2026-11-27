import MindFormal.Tools.A617Choice.Incidence
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set

/-- 16.26.9, DW6's explicit independent Bernoulli qualification, for every
finite number of plays including zero. Only this independently specified
sample gets the product formula. On an event-absent learning interval its
event-delivery integral is exactly zero for any actual endogenous weight.
The initial bank, baseline, other-content, innovation and semantic terms
are untouched. No independence of an adaptive native play stream is inferred. -/
@[clause "16.26" 9]
theorem result_16_26_9_L621 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (m : ℕ) (X : Fin m → Ω → Bool)
    (hind : iIndepFun X μ) (hX : ∀ j, Measurable (X j)) (p : ℝ)
    (hp : ∀ j, μ.real {ω | X j ω = true} = p) :
    μ.real {ω | ∀ j, X j ω = false} = (1 - p) ^ m ∧
    ∀ (weight event : ℝ → ℝ) (t : ℝ),
      (∀ s ∈ uIcc 0 t, event s = 0) →
      (∫ s in 0..t, weight s * event s) = 0 :=
  ⟨independent_nonevent m X hind hX p hp, absent_event_integral⟩

end
end MindFormal.A617Choice
