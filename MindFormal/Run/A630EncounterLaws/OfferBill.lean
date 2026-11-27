import MindFormal.Run.A630EncounterLaws.EqualOffers
import MindFormal.Tools.A630EncounterLaws.PrivateScalar

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A finite probability comparison needs only two set inclusions. It
also applies to outer probabilities, so no event measurability is
silently assumed for an arbitrary conditional continuation. -/
theorem probability_bill {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E F B : Set Ω)
    (same : ∀ ω ∉ B, ω∈E ↔ ω∈F) : |μ.real E-μ.real F| ≤ μ.real B := by
  have hEF : E ⊆ F∪B := by
    intro ω h
    by_cases hb : ω∈B
    · exact Or.inr hb
    · exact Or.inl ((same ω hb).mp h)
  have hFE : F ⊆ E∪B := by
    intro ω h
    by_cases hb : ω∈B
    · exact Or.inr hb
    · exact Or.inl ((same ω hb).mpr h)
  have h₁ := (measureReal_mono (μ:=μ) hEF).trans (measureReal_union_le F B)
  have h₂ := (measureReal_mono (μ:=μ) hFE).trans (measureReal_union_le E B)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The complete equal-offer bill charges failure of the live-score
certificate, Gaussian cap violations and small gaps. The native event is
read from actual V records; its label is proved internally. -/
theorem native_offer_bill [IsProbabilityMeasure μ]
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    [∀ i,Nonempty (QuotingOutput r i)] [∀ i,LinearOrder (QuotingOutput r i)]
    (H : ℝ≥0) (k : Fin N → ℕ) (values : ∀ i,Ω → QuotingOutput r i → ℝ)
    (A ν β error low high left right : Fin N → ℝ)
    (a : ∀ i,QuotingOutput r i) :
    let certificate := {ω | ¬ ∀ i,EqualOfferBounds r H ω i (k i) (values i ω)
      (A i) (ν i) (β i) (error i) (low i) (high i) (left i) (right i)}
    let caps := {ω | ¬ ∀ i d,low i≤values i ω d ∧ values i ω d≤high i}
    let gaps := {ω | ¬ ∀ i d,d≠Quantal.winner (values i ω) →
      2*error i<β i*(values i ω (Quantal.winner (values i ω))-values i ω d)}
    |μ.real {ω | ∀ i,∃ t∈Icc (left i) (right i),
        (r.records H ω i false).val.val (k i)=(t,Sum.inl (a i).val)}-
      μ.real {ω | ∀ i,Quantal.winner (values i ω)=a i}| ≤
      μ.real certificate+μ.real caps+μ.real gaps := by
  dsimp only
  let B₁ := {ω | ¬ ∀ i,EqualOfferBounds r H ω i (k i) (values i ω)
    (A i) (ν i) (β i) (error i) (low i) (high i) (left i) (right i)}
  let B₂ := {ω | ¬ ∀ i d,low i≤values i ω d ∧ values i ω d≤high i}
  let B₃ := {ω | ¬ ∀ i d,d≠Quantal.winner (values i ω) →
    2*error i<β i*(values i ω (Quantal.winner (values i ω))-values i ω d)}
  apply (probability_bill μ _ _ ((B₁∪B₂)∪B₃) ?_).trans
    (((measureReal_union_le (B₁∪B₂) B₃).trans
      (add_le_add (measureReal_union_le B₁ B₂) le_rfl)))
  intro ω hb
  have hc : ∀ i,EqualOfferBounds r H ω i (k i) (values i ω)
      (A i) (ν i) (β i) (error i) (low i) (high i) (left i) (right i) := by
    by_contra h
    exact hb (Or.inl (Or.inl h))
  have hcap : ∀ i d,low i≤values i ω d ∧ values i ω d≤high i := by
    by_contra h
    exact hb (Or.inl (Or.inr h))
  have hgap : ∀ i d,d≠Quantal.winner (values i ω) →
      2*error i<β i*(values i ω (Quantal.winner (values i ω))-values i ω d) := by
    by_contra h
    exact hb (Or.inr h)
  have marked (i : Fin N) := equal_offer_native_mark (hc i) (hcap i)
    (Quantal.winner (values i ω)) (hgap i)
  constructor
  · intro hn i
    obtain ⟨s,_,hs⟩ := hn i
    obtain ⟨t,_,ht⟩ := marked i
    apply Subtype.ext
    exact Sum.inl.inj (congrArg Prod.snd (ht.symm.trans hs))
  · intro ha i
    simpa only [ha i] using marked i

end
end MindFormal.A630EncounterLaws
