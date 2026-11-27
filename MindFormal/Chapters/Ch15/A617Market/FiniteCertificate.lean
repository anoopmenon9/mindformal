import MindTag
import MindFormal.Run.A617Market.FiniteCertificate

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market
noncomputable section
open MeasureTheory Set GroupsWorld A595Trade
open scoped NNReal

/-- 18.11.33, L618. P: a complete actual continuation, a finite represented
price calendar, initial feasible ledger and measurable reference histories.
H: PM1.9's common complete-path/stream/strip event has the stated failure
allowance; on that event the finite full guard/score enclosures cover every
quote and both first assents, including all refusal, deadline and earlier
commitment branches. C: PM1.10's TV bound for the WHOLE vector of paid-price
marks, with a failure mark at each unsuccessful encounter. The certificate
retains actual releases, all rivals, every earlier eligible event and the
complete native path. Event correctness and equality of every recursively
settled incoming ledger are proved, not assumed as mark agreement. The one
common-event allowance includes the original-noise, strip and stream bill
once. No infinite-time or invariant claim is made. -/
@[clause "18.11" 33]
theorem result_18_11_33_L618 {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J) (H : ℝ≥0)
    (offers : List (Ticket M × Fin K)) (s : Ledger N) (reference : Ω → Histories M)
    (href : Measurable reference) (good : Set Ω) (ε : ℝ)
    (cert : ∀ ω ∈ good,∀ o ∈ offers,TicketDecision r H ω (reference ω) o.1)
    (bad : μ.real goodᶜ ≤ ε) :
    tv (MarkedMass.ofLaw μ (fun ω ↦ FinitePaid.vector offers (nativeHistories r H ω) s)
      (FinitePaid.measurable_vector (nativeHistories_measurable r H) offers s)).mass
      (MarkedMass.ofLaw μ (fun ω ↦ FinitePaid.vector offers (reference ω) s)
        (FinitePaid.measurable_vector href offers s)).mass ≤ ε :=
  finite_native_vector_tv r H offers s reference href good ε cert bad

end
end MindFormal.A617Market
