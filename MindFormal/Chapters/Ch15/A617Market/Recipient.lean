import MindTag
import MindFormal.Run.A617Market.Recipient

set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade ItoFiltration
open scoped BigOperators NNReal

/-- 18.11.48, L618. P: a literal finite accepted-price input and a recipient
prepared on the same independent probability ground for every input class.
Each price indexes a complete observed continuation; read sees its actual
future native histories. H: read is measurable, the price law is a probability.
C: the complete response law is the price mixture of these actual continuation
laws. The second conjunct gives the exact two-price factorization, including
the recipient's possibly imperfect discrimination of the two literal inputs.
No equality with a direct-experience response is assumed. -/
@[clause "18.11" 48]
theorem result_18_11_48_L618
    {Ω J T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace T]
    {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    (H : ℝ≥0) (read : Histories M → T) (hr : Measurable read) :
    (∀ (r : Fin K → ObservedContinuation μ ℱ (Fin N) M n V Λ J)
      (P : Measure (Fin K)) [IsProbabilityMeasure P] (C : Set T), MeasurableSet C →
      (recipientChannel r H read ∘ₘ P).real C=
        ∑ p, P.real {p}*μ.real {ω | read (nativeHistories (r p) H ω) ∈ C}) ∧
    (∀ (r : Fin 2 → ObservedContinuation μ ℱ (Fin N) M n V Λ J)
      (P Q : Measure (Fin 2)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (C : Set T), MeasurableSet C →
      (recipientChannel r H read ∘ₘ Q).real C-(recipientChannel r H read ∘ₘ P).real C=
        (Q.real {1}-P.real {1})*
          (μ.real {ω | read (nativeHistories (r 1) H ω) ∈ C}-
            μ.real {ω | read (nativeHistories (r 0) H ω) ∈ C})) := by
  constructor
  · intro r P _ C hC
    exact recipient_mixture r H read hr P hC
  · intro r P Q _ _ C hC
    exact two_price_mixture_difference r H read hr P Q hC

end
end MindFormal.A617Market
