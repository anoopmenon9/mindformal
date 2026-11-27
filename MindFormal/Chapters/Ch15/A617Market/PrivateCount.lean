import MindTag
import MindFormal.Tools.A617Market.PrivateCount
import MindFormal.Run.A617Market.Marks

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade MarketComparisonMath
open scoped BigOperators NNReal

/-- 18.11.26, L618. P: the complete family of actual native paid-price
laws, independent nondegenerate private binary delivery classes, and each
buyer's complete private input/innovation record channel. H: the printed
permutation-equivariant selected component makes the actual high-price
fraction a strictly increasing function h of count; conditional on that
buyer's own class, its entire private-record law is independent of others.
C: equality of actual accepted distributions forces equal counts, every
own-class fiber retains strictly positive variance of the identified
fraction, and no function of the complete private record can recover it.
The private record may contain arbitrary measurable data; it is not
replaced by a bit, a single mark, or an independently redrawn recipient.
The count-separating condition is tested on actual normalized paid rows,
not inferred from exchangeability or borrowed from a Gaussian corner. -/
@[clause "18.11" 26]
theorem result_18_11_26_L618 {Ω J T : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace T] {N K : ℕ} (hN : 2≤N)
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    (r : (Fin N → Bool) → ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (offers : List (Ticket M × Fin K)) (s : Ω → Ledger N)
    (hs : LedgerMeasurable s) (high : Fin K)
    (p : Fin N → ℝ) (hp : ∀ j,0<p j ∧ p j<1)
    (h : ℕ → ℝ) (hh : StrictMono h)
    (hactual : ∀ v,acceptedProbability (paidMass (r v) H offers s hs) high=h (classCount v))
    (i : Fin N) (privateRecord : (Fin N → Bool) → Ω → T)
    (R : Bool → Measure T) [∀ b,IsProbabilityMeasure (R b)]
    (hprivate : ∀ v,μ.map (privateRecord v)=R (v i)) :
    (∀ v w, (∀ k,acceptedProbability (paidMass (r v) H offers s hs) k=
      acceptedProbability (paidMass (r w) H offers s hs) k) → classCount v=classCount w) ∧
    (∀ b : Bool,0<ConditionalMassResponse.variance
      (fun v : Fin N → Bool ↦ if v i=b then classWeight p v else 0)
      (fun v ↦ acceptedProbability (paidMass (r v) H offers s hs) high)) ∧
    (∀ (likelihood : Bool → T → ℝ) (z : T),
      (∀ b,0≤likelihood b z) → (∃ b,0<likelihood b z) →
      0<ConditionalMassResponse.variance
        (fun v : Fin N → Bool ↦ classWeight p v*likelihood (v i) z)
        (fun v ↦ acceptedProbability (paidMass (r v) H offers s hs) high)) ∧
    (¬∃ decode : T → ℝ,∀ v : Fin N → Bool,
      ∀ᵐ z ∂μ.map (privateRecord v),decode z=
        acceptedProbability (paidMass (r v) H offers s hs) high) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v w he
    apply hh.injective
    simpa only [hactual] using he high
  · intro b
    simpa only [hactual] using private_class_variance_positive hN p hp h hh i b
  · intro likelihood z hn he
    simpa only [hactual] using private_posterior_variance_positive hN p hp h hh i
      (fun b ↦ likelihood b z) hn he
  · simpa only [hprivate,hactual] using private_record_no_decoder hN i R h hh

end
end MindFormal.A617Market
