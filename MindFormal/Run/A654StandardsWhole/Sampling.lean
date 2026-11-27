import MindFormal.Run.A654StandardsWhole.Record
import MindFormal.Tools.A654StandardsWhole.RecordPrice

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards A640Standards.NativeRows
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

variable {Ω A J X Obs Ξ I : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [MeasurableSpace Ξ] [Fintype Obs] [Fintype I] [Nonempty I]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))
  {D : A → Type*} [∀ a, Fintype (D a)] [∀ a, Nonempty (D a)]
  [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]
  (decode : (a : A) → Fin (N a) → Option (D a)) (fallback : (a : A) → D a)

def samplingObservable (f : Obs → OfferRecord A N n V Λ Unit → ℝ) :
    (Obs ⊕ ((a : A) → D a)) → OfferRecord A N n V Λ Unit → ℝ
  | .inl q => f q
  | .inr s => {r | p.completeProfile decode fallback r=s}.indicator (fun _ ↦ 1)

def sampleDenominator (Z : I → Ξ → OfferRecord A N n V Λ Unit)
    (f : Obs → OfferRecord A N n V Λ Unit → ℝ) : Ξ → ℝ :=
  empirical Z (completeObservable (p.completeRecords decode)
    (samplingObservable p decode fallback f) none)

def sampleNumerator (Z : I → Ξ → OfferRecord A N n V Λ Unit)
    (f : Obs → OfferRecord A N n V Λ Unit → ℝ)
    (q : Obs ⊕ ((a : A) → D a)) : Ξ → ℝ :=
  empirical Z (completeObservable (p.completeRecords decode)
    (samplingObservable p decode fallback f) (some q))

omit [∀ a, Nonempty (D a)] in
/-- The full finite joint alphabet, all declared bounded tests and their
one shared completion denominator are charged in the same sample event. -/
theorem sampled_completed_record
    (positive : 0 < (p.kernel E ∘ₘ μ.map p.enter).real (p.completeRecords decode))
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Z : I → Ξ → OfferRecord A N n V Λ Unit) (hm : ∀ i, Measurable (Z i))
    (hind : iIndepFun (m := fun _ ↦ inferInstance) Z ν)
    (law : ∀ i, HasLaw (Z i) (p.kernel E ∘ₘ μ.map p.enter) ν)
    (f : Obs → OfferRecord A N n V Λ Unit → ℝ) (hf : ∀ q, Measurable (f q))
    (bounds : ∀ q r, f q r ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (small : ε < (p.kernel E ∘ₘ μ.map p.enter).real (p.completeRecords decode)) :
    let mass := (p.kernel E ∘ₘ μ.map p.enter).real (p.completeRecords decode)
    let S := p.completedLaw E (μ.map p.enter) decode fallback positive
    ∃ good : Set Ξ, MeasurableSet good ∧
      1-min 1 (((Fintype.card Obs : ℝ)+(Fintype.card ((a : A) → D a) : ℝ)+1)*2*
        Real.exp (-2*(Fintype.card I : ℝ)*ε^2)) ≤ ν.real good ∧
      ∀ ω ∈ good,
        |sampleDenominator p decode fallback Z f ω-mass| < ε ∧
        0 < sampleDenominator p decode fallback Z f ω ∧
        (∀ q, |sampleNumerator p decode fallback Z f (.inl q) ω /
            sampleDenominator p decode fallback Z f ω-
          ∫ r, f q r ∂(p.completedMeasure E (μ.map p.enter) decode)| ≤ 2*ε/(mass-ε)) ∧
        (∀ s, |sampleNumerator p decode fallback Z f (.inr s) ω /
            sampleDenominator p decode fallback Z f ω-S.joint s| ≤ 2*ε/(mass-ε)) ∧
        MarkError.tv (fun s ↦ sampleNumerator p decode fallback Z f (.inr s) ω /
            sampleDenominator p decode fallback Z f ω) S.joint ≤
          (Fintype.card ((a : A) → D a) : ℝ)*ε/(mass-ε) := by
  dsimp only
  let ρ := p.kernel E ∘ₘ μ.map p.enter
  let complete := p.completeRecords decode
  have hc : MeasurableSet complete := p.completeRecords_measurable decode
  have hfm (q : Obs ⊕ ((a : A) → D a)) :
      Measurable (samplingObservable p decode fallback f q) := by
    cases q with
    | inl q => exact hf q
    | inr s =>
      exact measurable_const.indicator
        ((p.completeProfile_measurable decode fallback) (measurableSet_singleton s))
  have hfb (q : Obs ⊕ ((a : A) → D a)) (r) :
      samplingObservable p decode fallback f q r ∈ Icc (0 : ℝ) 1 := by
    cases q with
    | inl q => exact bounds q r
    | inr s => by_cases h : p.completeProfile decode fallback r=s <;>
        simp [samplingObservable,h]
  obtain ⟨good,hg,hp,hh⟩ := complete_sampling ν ρ Z hm hind law complete hc positive
    (samplingObservable p decode fallback f) hfm hfb hε small
  have cell (s : (a : A) → D a) :
      (∫ r, complete.indicator (samplingObservable p decode fallback f (.inr s)) r ∂ρ)/
          ρ.real complete =
        (p.completedLaw E (μ.map p.enter) decode fallback positive).joint s := by
    rw [← conditioned_integral ρ complete hc]
    change (∫ r, {r | p.completeProfile decode fallback r=s}.indicator
      (fun _ ↦ (1 : ℝ)) r ∂(cond ρ complete))=choiceMass (cond ρ complete)
        (p.completeProfile decode fallback) s
    have hmcell : MeasurableSet {r | p.completeProfile decode fallback r=s} :=
      (p.completeProfile_measurable decode fallback) (measurableSet_singleton s)
    simpa only [smul_eq_mul,mul_one,choiceMass] using
      integral_indicator_const (μ := cond ρ complete) (1 : ℝ) hmcell
  refine ⟨good,hg,by simpa only [Fintype.card_sum,Nat.cast_add] using hp,fun ω hω ↦ ?_⟩
  obtain ⟨hd,hpos,hs⟩ := hh ω hω
  have hcells (s) := (hs (.inr s)).2
  simp_rw [cell] at hcells
  refine ⟨hd,hpos,?_,hcells,?_⟩
  · intro q
    have h := (hs (.inl q)).2
    rw [← conditioned_integral ρ complete hc] at h
    exact h
  · have ht := Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦ hcells s)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
    unfold MarkError.tv
    have ht' : (∑ s, |sampleNumerator p decode fallback Z f (.inr s) ω /
          sampleDenominator p decode fallback Z f ω-
        (p.completedLaw E (μ.map p.enter) decode fallback positive).joint s|) ≤
      (Fintype.card ((a : A) → D a) : ℝ)*(2*ε/
        ((p.kernel E ∘ₘ μ.map p.enter).real (p.completeRecords decode)-ε)) := ht
    exact (div_le_div_of_nonneg_right ht' (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end
end MindFormal.A654StandardsWhole
