import MindFormal.Chapters.Ch17.A654StandardsWhole.SampledSweep

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision MenuGames
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J Q X Obs ReadObs K Ξ I : Type*}
  [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [Fintype A] [Fintype Q]
  [Fintype K] [Fintype Obs] [Finite J] [MeasurableSpace Ξ] [Fintype I] [Nonempty I]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {D : A → Type*} [∀ a, Fintype (D a)] [∀ a, Nonempty (D a)]
  [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]

omit [∀ a, Nonempty (D a)] in
/-- P: one complete native comparison supplies full original state,
stream/innovation/stop and first-clock events, the specified semantic,
finite probability, utility and complete joint-game tests, their whole-path
first-exit brackets and strictly separated orders. Both finite sweep
directions use this same experiment family and sampled complete records.
H: primitive coefficient/profile/stream/full-rival/clock envelopes at every
earlier load, fixed meanings/unit/menu/payoff, and the printed actual
completed-law payoff/product/completion holds for the game. Independent
sample units are complete episodes; coordinates, times, acts and different
loads within an episode need not be independent. Bounded record tests are
arbitrary; the calibrated read observers additionally have their declared
deterministic regularity and are included in that finite test family.
C: events and sampling error are constructed. The price includes original
noise and preparation failures, native read error, completion mass, the
empirical denominator and the finite test/alphabet/load/sweep union. Only
strictly disjoint exit brackets or margins exceeding the displayed total
price resolve an order/verdict. No grid is an uncountable event, exhausted
certificate is not failure, and no behavioral limit is inferred. -/
@[clause "19.63" 7]
theorem result_19_63_7_L655
    (T : TransferData (N := N) (n := n) (V := V) (Λ := Λ)
      (Q := Q) (X := X) (D := D) hB)
    (O : BoundedReadObservers Q ReadObs) (load : K → ℝ≥0)
    (f : Obs → OfferRecord A N n V Λ Unit → ℝ) (hf : ∀ q, Measurable (f q))
    (bounds : ∀ q r, f q r ∈ Icc (0 : ℝ) 1)
    (observerIndex : ReadObs → Obs)
    (observer_bridge : ∀ o, f (observerIndex o) = transferObserver T O o)
    (entry_zero : T.protocol.entry = fun _ ↦ 0)
    (exit_H : T.protocol.exit = fun _ ↦ (T.H : WithTop ℝ≥0))
    (protocol_index : T.protocol.index = T.index)
    (round_covers : T.H ≤ (T.protocol.round : ℝ≥0))
    (entry_closed : T.protocol.entryBefore = true)
    (deadline_closed : T.protocol.deadlineClosed = true)
    (entry_nonnegative : ∀ a, 0 ≤ T.entry a)
    (deadline_horizon : ∀ a, T.deadline a ≤ T.H)
    (S : SweepData (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (sweepIndex : Bool → K) (sweepTest : Bool → Obs)
    (sweep_observable : ∀ d, f (sweepTest d) = sweepAfterObservable S d)
    (sweep_experiment : ∀ d, S.E d = T.E (load (sweepIndex d)))
    (sweep_horizon : ∀ d, S.H d ≤ T.H)
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Z : K → I → Ξ → OfferRecord A N n V Λ Unit)
    (hm : ∀ k i, Measurable (Z k i))
    (hind : ∀ k, iIndepFun (m := fun _ ↦ inferInstance) (Z k) ν)
    (law : ∀ k i, HasLaw (Z k i) (μ.map (actualRecord (T.E (load k)) T.protocol)) ν)
    {ε : ℝ} (hε : 0 ≤ ε) (small : ∀ k, ε < completeMass T (load k)) :
    (∀ l, TransferEvent T l) ∧
    (∀ l, ∃ good : Set Ω, MeasurableSet good ∧
      1-familyBill (T.E l) (T.C l) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ a,
        FirstEligible (E := T.E l) (a := a) (H := T.H) ω
          (T.index a) (T.winner l a) (T.entry a) (T.deadline a) ∧
        (T.protocol.actRead (actualRecord (T.E l) T.protocol ω)).2.1 a = some (T.winner l a) ∧
        EncounterProtocol.menuRead T.decode
          (T.protocol.actRead (actualRecord (T.E l) T.protocol ω)) a = T.decode a (T.winner l a)) ∧
    FiniteLoadTransfer T load ∧
    (∀ k l, 0 < l → l < T.lower k → transferTests T l k) ∧
    (∀ k, ¬ transferTests T (T.upper k) k) ∧
    (∀ k, (T.lower k : ℝ≥0∞) ≤ FirstExit.outward (fun l ↦ transferTests T l k) ∧
      FirstExit.outward (fun l ↦ transferTests T l k) ≤ T.upper k) ∧
    (∀ i j, T.upper i < T.lower j →
      FirstExit.outward (fun l ↦ transferTests T l i) <
        FirstExit.outward (fun l ↦ transferTests T l j)) ∧
    FirstExit.outward (fun l ↦ ∀ k, transferTests T l k) =
      ⨅ k, FirstExit.outward (fun l ↦ transferTests T l k) ∧
    NativeSweep S ∧
    (∀ d i, HasLaw (Z (sweepIndex d) i) (μ.map (actualRecord (S.E d) T.protocol)) ν) ∧
    (∀ d t, t ≤ S.H d → ∀ a i ω,
      recordActivity a t i (actualRecord (S.E d) T.protocol ω) =
        activity (S.E d).observed a t ω i) ∧
    (∀ k, T.protocol.kernel (T.E (load k)) ∘ₘ μ.map T.protocol.enter =
      μ.map (actualRecord (T.E (load k)) T.protocol)) ∧
    SampleTransfer T O load f observerIndex ν Z ε ∧
    SweepSampled T O load f observerIndex S sweepIndex sweepTest ν Z ε := by
  obtain ⟨hb,ho,hi⟩ := transfer_brackets T
  have sample := sample_transfer T O load f hf bounds observerIndex observer_bridge
    entry_zero exit_H ν Z hm hind law hε small
  have marked (l : ℝ≥0) : ∃ good : Set Ω, MeasurableSet good ∧
      1-familyBill (T.E l) (T.C l) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ a,
        FirstEligible (E := T.E l) (a := a) (H := T.H) ω
          (T.index a) (T.winner l a) (T.entry a) (T.deadline a) ∧
        (T.protocol.actRead (actualRecord (T.E l) T.protocol ω)).2.1 a = some (T.winner l a) ∧
        EncounterProtocol.menuRead T.decode
          (T.protocol.actRead (actualRecord (T.E l) T.protocol ω)) a =
            T.decode a (T.winner l a) := by
    obtain ⟨good,hm,hp,_,_,hw⟩ := transfer_event T l
    refine ⟨good,hm,hp,fun ω hω a ↦ ⟨hw ω hω a,?_⟩⟩
    obtain ⟨t,ht,slot,_⟩ := hw ω hω a
    have ha := recordAct_actual (T.E l) T.protocol entry_zero exit_H round_covers
      entry_closed deadline_closed a ω
      ⟨(entry_nonnegative a).trans ht.1,ht.2.trans (deadline_horizon a)⟩ (T.winner l a)
      (by simpa only [protocol_index] using slot)
    exact ⟨ha,by simp only [EncounterProtocol.menuRead,ha,Option.bind_some]⟩
  refine ⟨transfer_event T,marked,finite_load_transfer T load,transfer_inside T,transfer_outside T,
    hb,ho,hi,sweep_transfer S,?_,?_,fun k ↦ actualRecord_law (T.E (load k)) T.protocol,
    sample,sampled_sweeps T O load f observerIndex S sweepIndex sweepTest ν Z ε
      entry_zero exit_H sweep_experiment sweep_horizon sweep_observable sample⟩
  · intro d i
    rw [sweep_experiment]
    exact law (sweepIndex d) i
  · intro d t ht a i ω
    exact recordActivity_actual (S.E d) T.protocol (ht.trans (sweep_horizon d))
      entry_zero exit_H a i ω

end
end MindFormal.A654StandardsWhole
