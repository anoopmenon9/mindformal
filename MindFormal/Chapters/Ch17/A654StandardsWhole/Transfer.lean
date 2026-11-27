import MindFormal.Chapters.Ch17.A654StandardsWhole.FiniteTransfer

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision MenuGames
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J Q X Obs ReadObs K Ξ I : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Fintype Q] [Fintype K] [Fintype Obs] [Finite J]
  [MeasurableSpace Ξ] [Fintype I] [Nonempty I]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {D : A → Type*} [∀ a, Fintype (D a)] [∀ a, Nonempty (D a)]
  [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]
  (T : TransferData (N := N) (n := n) (V := V) (Λ := Λ)
    (Q := Q) (X := X) (D := D) hB)
  (O : BoundedReadObservers Q ReadObs) (load : K → ℝ≥0)

def completeMass (l : ℝ≥0) : ℝ :=
  (T.protocol.kernel (T.E l) ∘ₘ μ.map T.protocol.enter).real
    (T.protocol.completeRecords T.decode)

def sampleFamilyBill (ε : ℝ) : ℝ :=
  min 1 ((Fintype.card K : ℝ) * min 1
    (((Fintype.card Obs : ℝ)+(Fintype.card ((a : A) → D a) : ℝ)+1)*2*
      Real.exp (-2*(Fintype.card I : ℝ)*ε^2)))

def empiricalObserver (f : Obs → OfferRecord A N n V Λ Unit → ℝ)
    (observerIndex : ReadObs → Obs) (Z : I → Ξ → OfferRecord A N n V Λ Unit)
    (o : ReadObs) (ω : Ξ) : ℝ :=
  sampleNumerator T.protocol T.decode T.fallback Z f (.inl (observerIndex o)) ω /
    sampleDenominator T.protocol T.decode T.fallback Z f ω

def combinedObserverPrice (ε : ℝ) (l : ℝ≥0) (o : ReadObs) : ℝ :=
  2*ε/(completeMass T l-ε)+observerTotalPrice T O l o

def SampleAt (f : Obs → OfferRecord A N n V Λ Unit → ℝ)
    (observerIndex : ReadObs → Obs) (Z : K → I → Ξ → OfferRecord A N n V Λ Unit)
    (ε : ℝ) (k : K) (ω : Ξ) : Prop :=
      |sampleDenominator T.protocol T.decode T.fallback (Z k) f ω-
        completeMass T (load k)| < ε ∧
      0 < sampleDenominator T.protocol T.decode T.fallback (Z k) f ω ∧
      (∀ q, |sampleNumerator T.protocol T.decode T.fallback (Z k) f (.inl q) ω /
          sampleDenominator T.protocol T.decode T.fallback (Z k) f ω-
        ∫ r, f q r ∂(T.protocol.completedMeasure (T.E (load k))
          (μ.map T.protocol.enter) T.decode)| ≤ 2*ε/(completeMass T (load k)-ε)) ∧
      (∀ o, |empiricalObserver T f observerIndex (Z k) o ω-
          O.observe o (referenceReads T (load k))| ≤
        combinedObserverPrice T O ε (load k) o) ∧
      (∀ s, |sampleNumerator T.protocol T.decode T.fallback (Z k)
          f (.inr s) ω /
            sampleDenominator T.protocol T.decode T.fallback (Z k) f ω-
          (transferLaw T (load k)).joint s| ≤ 2*ε/(completeMass T (load k)-ε)) ∧
      MarkError.tv (fun s ↦ sampleNumerator T.protocol T.decode T.fallback (Z k)
          f (.inr s) ω /
            sampleDenominator T.protocol T.decode T.fallback (Z k) f ω)
        (transferLaw T (load k)).joint ≤
          (Fintype.card ((a : A) → D a) : ℝ)*ε/(completeMass T (load k)-ε) ∧
      ∀ o bar,
        (O.observe o (referenceReads T (load k))+combinedObserverPrice T O ε (load k) o < bar →
          empiricalObserver T f observerIndex (Z k) o ω < bar) ∧
        (bar ≤ O.observe o (referenceReads T (load k))-combinedObserverPrice T O ε (load k) o →
          bar ≤ empiricalObserver T f observerIndex (Z k) o ω)

def SampleTransfer (f : Obs → OfferRecord A N n V Λ Unit → ℝ)
    (observerIndex : ReadObs → Obs) (ν : Measure Ξ)
    (Z : K → I → Ξ → OfferRecord A N n V Λ Unit) (ε : ℝ) : Prop :=
  ∃ good : Set Ξ, MeasurableSet good ∧
    1-sampleFamilyBill (K := K) (Obs := Obs) (I := I) (D := D) ε ≤ ν.real good ∧
    ∀ ω ∈ good, ∀ k, SampleAt T O load f observerIndex Z ε k ω

omit [∀ a, Nonempty (D a)] in
theorem sample_transfer
    (f : Obs → OfferRecord A N n V Λ Unit → ℝ) (hf : ∀ q, Measurable (f q))
    (bounds : ∀ q r, f q r ∈ Icc (0 : ℝ) 1)
    (observerIndex : ReadObs → Obs)
    (observer_bridge : ∀ o, f (observerIndex o) = transferObserver T O o)
    (entry_zero : T.protocol.entry = fun _ ↦ 0)
    (exit_H : T.protocol.exit = fun _ ↦ (T.H : WithTop ℝ≥0))
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Z : K → I → Ξ → OfferRecord A N n V Λ Unit)
    (hm : ∀ k i, Measurable (Z k i))
    (hind : ∀ k, iIndepFun (m := fun _ ↦ inferInstance) (Z k) ν)
    (law : ∀ k i, HasLaw (Z k i) (μ.map (actualRecord (T.E (load k)) T.protocol)) ν)
    {ε : ℝ} (hε : 0 ≤ ε) (small : ∀ k, ε < completeMass T (load k)) :
    SampleTransfer T O load f observerIndex ν Z ε := by
  have hlaw (k i) : HasLaw (Z k i)
      (T.protocol.kernel (T.E (load k)) ∘ₘ μ.map T.protocol.enter) ν := by
    rw [actualRecord_law]
    exact law k i
  choose good hg hp hh using (fun k ↦ sampled_completed_record (T.E (load k)) T.protocol
    T.decode T.fallback (T.positive (load k)) ν (Z k) (hm k) (hind k) (hlaw k)
    f hf bounds hε (small k))
  have hb (k) : ν.real (good k)ᶜ ≤ min 1
      (((Fintype.card Obs : ℝ)+(Fintype.card ((a : A) → D a) : ℝ)+1)*2*
        Real.exp (-2*(Fintype.card I : ℝ)*ε^2)) := by
    have hc := probReal_add_probReal_compl (μ := ν) (hg k)
    linarith [hp k]
  obtain ⟨joint,hj,_,hmem,hprob⟩ := finite_certificate_event ν univ MeasurableSet.univ
    (ε := 0) (by simp) (fun k ↦ (good k)ᶜ) _ hb
    (Q := fun _ ↦ True) (Filter.Eventually.of_forall (fun _ ↦ trivial))
  refine ⟨joint,hj,by simpa [sampleFamilyBill] using hprob,fun ω hω k ↦ ?_⟩
  have hk : ω ∈ good k := not_not.mp ((hmem ω hω).2 k)
  obtain ⟨hd,hpos,hobs,hcells,htv⟩ := hh k ω hk
  have herr (o) : |empiricalObserver T f observerIndex (Z k) o ω-
      O.observe o (referenceReads T (load k))| ≤ combinedObserverPrice T O ε (load k) o := by
    have ht := abs_sub_le (empiricalObserver T f observerIndex (Z k) o ω)
      (∫ r, transferObserver T O o r ∂(T.protocol.completedMeasure (T.E (load k))
        (μ.map T.protocol.enter) T.decode)) (O.observe o (referenceReads T (load k)))
    have hro := hobs (observerIndex o)
    rw [observer_bridge o] at hro
    exact ht.trans (add_le_add hro
      (observer_reference_price T O entry_zero exit_H (load k) o))
  refine ⟨hd,hpos,hobs,herr,hcells,htv,fun o bar ↦ ?_⟩
  constructor <;> intro h <;> linarith [(abs_le.mp (herr o)).1,(abs_le.mp (herr o)).2]

end
end MindFormal.A654StandardsWhole
