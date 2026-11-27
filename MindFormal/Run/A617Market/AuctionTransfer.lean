import MindFormal.Run.A617Market.AuctionEnclosure
import MindFormal.Run.A617Market.Coupling

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open Set MeasureTheory GroupsWorld A595Trade MarketComparisonMath
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

structure QueueCertificate (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (ref : Histories M) where
  slot : ∀ a k,SlotBracket r H ω a k ((ref a).val k)
  priority : ∀ s t : Slot N (fullCap ref),
    ∀ u ∈ Icc (slot s.1 s.2.val).lo (slot s.1 s.2.val).hi,
    ∀ v ∈ Icc (slot t.1 t.2.val).lo (slot t.1 t.2.val).hi,
    (u<v ∨ u=v ∧ ordinal s≤ordinal t) ↔
      (((ref s.1).val s.2.val).1<((ref t.1).val t.2.val).1 ∨
        ((ref s.1).val s.2.val).1=((ref t.1).val t.2.val).1 ∧ ordinal s≤ordinal t)

/-- The finite read can be the complete capped mark vector, a sampled
opportunity, or a uniformly chosen fill slot padded by no trade. The same
one-event price includes every practice, cancellation and queue failure. -/
theorem native_book_tv {K R : Type*} [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] [IsProbabilityMeasure μ]
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J) (H : ℝ≥0)
    (ref : Ω → Histories M) (hr : Measurable ref)
    (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K)
    (read : Book (Fin N) K × List (Option (Fill (Fin N) K)) → R)
    (good : Set Ω) (cert : ∀ ω ∈ good,Nonempty (QueueCertificate r H ω (ref ω)))
    (eps : ℝ) (hbad : μ.real goodᶜ≤eps) :
    tv (MarkedMass.ofLaw μ
        (fun ω ↦ read (fullSnapshot price meaning initial (nativeHistories r H ω)))
        (full_read_measurable (nativeHistories_measurable r H) price meaning initial read)).mass
      (MarkedMass.ofLaw μ (fun ω ↦ read (fullSnapshot price meaning initial (ref ω)))
        (full_read_measurable hr price meaning initial read)).mass≤eps := by
  apply finite_mark_tv_enclosure _ _ _ _ good ?_ eps hbad
  intro ω hω
  obtain ⟨C⟩ := cert ω hω
  exact congrArg read (native_full_snapshot r H ω (ref ω) C.slot C.priority price meaning initial)

/-- PM1.11 for this full public book, including the positive acceptance
reserve. No bilateral-template ledger is substituted for the book. -/
theorem native_book_conditional {K : Type*} [Fintype K] [IsProbabilityMeasure μ]
    (P Q : MarkedMass (Option K)) (eps : ℝ) (he : tv P.mass Q.mass≤eps)
    (reserve : eps<∑ k,Q.mass (some k)) :
    0<∑ k,P.mass (some k) ∧
      tv (acceptedProbability (fun k ↦ P.mass (some k)))
        (acceptedProbability (fun k ↦ Q.mass (some k)))≤
          min 1 (2*eps/((∑ k,Q.mass (some k))-eps)) := by
  apply conditional_tv _ _ (fun _ ↦ P.nonnegative _) (fun _ ↦ Q.nonnegative _)
    eps _ reserve
  change markedTV (fun k ↦ P.mass (some k)) (fun k ↦ Q.mass (some k))≤eps
  rw [markedTV_option _ _ P.total Q.total]
  exact he

end
end MindFormal.A617Market.Auction
