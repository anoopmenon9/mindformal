import MindFormal.Chapters.Ch17.A654StandardsWhole.Transfer
import MindFormal.Chapters.Ch17.A654StandardsWhole.SweepRecord

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision MenuGames
open scoped NNReal ENNReal BigOperators

variable {Ω A J Q X Obs ReadObs K Ξ I : Type*}
  [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [Fintype A] [Fintype Q]
  [Fintype K] [Fintype Obs] [Finite J] [MeasurableSpace Ξ] [Fintype I] [Nonempty I]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {D : A → Type*} [∀ a, Fintype (D a)]
  [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]
  (T : TransferData (N := N) (n := n) (V := V) (Λ := Λ)
    (Q := Q) (X := X) (D := D) hB)
  (O : BoundedReadObservers Q ReadObs) (load : K → ℝ≥0)
  (f : Obs → OfferRecord A N n V Λ Unit → ℝ) (observerIndex : ReadObs → Obs)
  (S : SweepData (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (sweepIndex : Bool → K) (sweepTest : Bool → Obs)
  (ν : Measure Ξ) (Z : K → I → Ξ → OfferRecord A N n V Λ Unit) (ε : ℝ)

def SweepSampled : Prop :=
  ∃ good : Set Ξ, MeasurableSet good ∧
    1-sampleFamilyBill (K := K) (Obs := Obs) (I := I) (D := D) ε ≤ ν.real good ∧
    ∀ ω ∈ good, (∀ k, SampleAt T O load f observerIndex Z ε k ω) ∧
      ∀ d, |sampleNumerator T.protocol T.decode T.fallback (Z (sweepIndex d)) f
            (.inl (sweepTest d)) ω /
          sampleDenominator T.protocol T.decode T.fallback (Z (sweepIndex d)) f ω-1| ≤
        2*ε/(completeMass T (load (sweepIndex d))-ε)+
          sweepBill S/completeMass T (load (sweepIndex d))

omit [Nonempty I] in
/-- The two sweep indicators belong to the same finite observable family.
Their native and completion price adds to the derived empirical ratio price
on the very event used by every other test and joint cell. -/
theorem sampled_sweeps
    (entry_zero : T.protocol.entry = fun _ ↦ 0)
    (exit_H : T.protocol.exit = fun _ ↦ (T.H : WithTop ℝ≥0))
    (experiment : ∀ d, S.E d = T.E (load (sweepIndex d)))
    (horizon : ∀ d, S.H d ≤ T.H)
    (observable : ∀ d, f (sweepTest d) = sweepAfterObservable S d)
    (sample : SampleTransfer T O load f observerIndex ν Z ε) :
    SweepSampled T O load f observerIndex S sweepIndex sweepTest ν Z ε := by
  obtain ⟨good,hm,hp,hh⟩ := sample
  refine ⟨good,hm,hp,fun ω hω ↦ ⟨hh ω hω,fun d ↦ ?_⟩⟩
  have hsample := (hh ω hω (sweepIndex d)).2.2.1 (sweepTest d)
  rw [observable d] at hsample
  have positive : 0 < (T.protocol.kernel (S.E d) ∘ₘ μ.map T.protocol.enter).real
      (T.protocol.completeRecords T.decode) := by
    rw [experiment d]
    exact T.positive _
  have hn := sweep_record_price S T.protocol entry_zero exit_H horizon T.decode d positive
  rw [experiment d] at hn
  have ht := abs_sub_le
    (sampleNumerator T.protocol T.decode T.fallback (Z (sweepIndex d)) f
      (.inl (sweepTest d)) ω /
        sampleDenominator T.protocol T.decode T.fallback (Z (sweepIndex d)) f ω)
    (∫ r, sweepAfterObservable S d r ∂(T.protocol.completedMeasure
      (T.E (load (sweepIndex d))) (μ.map T.protocol.enter) T.decode)) 1
  exact ht.trans (add_le_add hsample hn)

end
end MindFormal.A654StandardsWhole
