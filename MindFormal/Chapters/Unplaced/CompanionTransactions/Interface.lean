import MindFormal.Run.CompanionTransactions.MarketInterface
import MindTag

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld RefusalRoutes
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 17.1.1. Acceptance is the designated mark of the FIRST actual native
V search, a measurable event on the original experiment. Release, qualification,
priority, all writers, original noise and both clock histories remain those
of the admitted experiment. No successful race is supplied as a premise. -/
@[clause "17.1" 1]
theorem result_17_1_1
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (a : A) (w : Fin (N a)) :
    MeasurableSet (firstAccepts E.observed H a w) ∧
      ∀ ω, ω ∈ firstAccepts E.observed H a w ↔
        ∃ t, (E.observed.nativeSearch H ω a false 0).event = some (t, w) :=
  ⟨firstAccepts_measurable E.observed H a w, firstAccepts_native E.observed H a w⟩

/-- 17.1.5. A competing terminal mark in the first native V slot is
nonacceptance, even if a later act would use the designated label. The
actual first slot is retained, rather than filtering the recorded history. -/
@[clause "17.1" 5]
theorem result_17_1_5
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (a : A) (w v : Fin (N a)) (different : v ≠ w) :
    Disjoint (firstAccepts E.observed H a v) (firstAccepts E.observed H a w) :=
  competing_terminal E.observed H a w v different

/-- 17.2.1. At the specified acceptance level the price boundary is the
topological boundary of the ACTUAL native acceptance-probability region.
Price indexes the complete mind/world experiment and does not itself
insert any primary delivery or universal reservation value. -/
@[clause "17.2" 1]
theorem result_17_2_1 {Price : Type*} [TopologicalSpace Price]
    (E : Price → NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (a : A) (w : Fin (N a)) (level : ℝ≥0∞) :
    priceBoundary E H a w level =
      frontier {p | level ≤ μ (firstAccepts (E p).observed H a w)} := rfl

variable {Mark : Type*} [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  {X : Type*} [MeasurableSpace X]

/-- 17.3.1. The entire actual post-offer context contains every first-round
state path, push, literal input and both clocks. Its actual next kernel
composes to the joint round law and determines every conditional next-round
event after positive-mass refusal. Equality of the selected complete
continuation laws is equivalent to equality of all measurable future
tests; inequality supplies a separating event. No zero-write implication
is inferred from a refusal label. -/
@[clause "17.3" 1]
theorem result_17_3_1
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter)
    {refusal : Set (X × OfferRecord A N n V Λ Mark)} (hr : MeasurableSet refusal)
    (hp : 0 < μ.real ((first.context E.observed enter) ⁻¹' refusal))
    (baseline : Kernel (X × OfferRecord A N n V Λ Mark) (OfferRecord A N n V Λ Mark)) :
    (μ.map (first.context E.observed enter)) ⊗ₘ
        (next.kernel E.observed c (first.context E.observed enter)) =
      μ.map (fun ω ↦ (first.context E.observed enter ω, next.record E.observed ω)) ∧
    IsProbabilityMeasure (selectedLaw μ (first.context E.observed enter) refusal) ∧
    (∀ accept, MeasurableSet accept →
      (∫ x, (next.kernel E.observed c (first.context E.observed enter) x).real accept
        ∂selectedLaw μ (first.context E.observed enter) refusal) =
      μ.real (((first.context E.observed enter) ⁻¹' refusal) ∩
        ((next.record E.observed) ⁻¹' accept)) /
        μ.real ((first.context E.observed enter) ⁻¹' refusal)) ∧
    ((next.kernel E.observed c (first.context E.observed enter) ∘ₘ
        selectedLaw μ (first.context E.observed enter) refusal) ≠
      baseline ∘ₘ selectedLaw μ (first.context E.observed enter) refusal ↔
      ∃ D, MeasurableSet D ∧
        (next.kernel E.observed c (first.context E.observed enter) ∘ₘ
          selectedLaw μ (first.context E.observed enter) refusal) D ≠
        (baseline ∘ₘ selectedLaw μ (first.context E.observed enter) refusal) D) :=
  ⟨complete_context_law E first next c he,
    selectedLaw_probability (first.measurable_context E.observed he) hr hp,
    fun _ ha ↦ complete_conditional_acceptance E first next c he hr ha,
    continuation_changed_iff _ _⟩

/-- 17.4.1. Payment/commitment comparisons use the actual full retained
post-response law and actual mind/world continuation kernels. When these
match (kernels only need match almost everywhere at reached contexts),
the complete future record laws agree. All causal returns and I–V/D4
writing remain inside the native experiments; a payment label is not a
new state variable or a primary reward. -/
@[clause "17.4" 1]
theorem result_17_4_1
    (E F : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark))
    (c : E.observed.InputCoding) (d : F.observed.InputCoding)
    {enter : Ω → X} (he : Measurable enter)
    (context : μ.map (first.context E.observed enter) =
      μ.map (first.context F.observed enter))
    (kernels : next.kernel E.observed c (first.context E.observed enter)
      =ᵐ[μ.map (first.context E.observed enter)]
      next.kernel F.observed d (first.context F.observed enter)) :
    μ.map (next.record E.observed) = μ.map (next.record F.observed) :=
  matched_next_law E F first next c d he context kernels

/-- 18.6.1. The relevant continuation kernel is the actual native
conditional next-round record distribution, already containing selection,
payment, causal return, clocks and learning. At each specified
context, a change of that RESULTING kernel is exactly a change on some
measurable future event. A change of a primitive return label or an
unreachable conditional version does not assert a future-law change. -/
@[clause "18.6" 1]
theorem result_18_6_1
    (E : NativeExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (first next : Round (Ω := Ω) (Mark := Mark)) (c : E.observed.InputCoding)
    (enter : Ω → X)
    (baseline : Kernel (X × OfferRecord A N n V Λ Mark) (OfferRecord A N n V Λ Mark)) :
    ∀ x,
      next.kernel E.observed c (first.context E.observed enter) x ≠ baseline x ↔
        ∃ D, MeasurableSet D ∧
          next.kernel E.observed c (first.context E.observed enter) x D ≠ baseline x D :=
  fun _ ↦ continuation_changed_iff _ _

end
end MindFormal.CompanionTransactions
