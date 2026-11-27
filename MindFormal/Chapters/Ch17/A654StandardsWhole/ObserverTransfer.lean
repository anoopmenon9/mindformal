import MindFormal.Chapters.Ch17.A654StandardsWhole.TransferExits
import MindFormal.Run.A654StandardsWhole.Observers
import MindFormal.Run.A654StandardsWhole.Sampling

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision MenuGames
open scoped NNReal ENNReal BigOperators

variable {Ω A J Q X Obs : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Fintype Q] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {D : A → Type*} [∀ a, Fintype (D a)] [∀ a, Nonempty (D a)]
  [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]
  (T : TransferData (N := N) (n := n) (V := V) (Λ := Λ)
    (Q := Q) (X := X) (D := D) hB)

def referenceReads (l : ℝ≥0) (q : Q) : ℝ :=
  (T.P l (T.player q)).comparison (T.port q) (T.time q)/T.chi

def referenceErrors (l : ℝ≥0) (q : Q) : ℝ :=
  (T.P l (T.player q)).error (T.port q) (T.time q)/T.chi

def readRegion (l : ℝ≥0) : Set (OfferRecord A N n V Λ Unit) :=
  profileRegion T.player (fun q ↦ (T.time q).val.toNNReal) T.port T.chi
    (referenceReads T l) (referenceErrors T l)

def transferObserver (O : BoundedReadObservers Q Obs) (o : Obs) :
    OfferRecord A N n V Λ Unit → ℝ :=
  recordObserver O T.player (fun q ↦ (T.time q).val.toNNReal) T.port T.chi o

def observerStatePrice (O : BoundedReadObservers Q Obs) (l : ℝ≥0) (o : Obs) : ℝ :=
  ∑ q, O.weight o q*max 0 (referenceErrors T l q)

def observerTotalPrice (O : BoundedReadObservers Q Obs) (l : ℝ≥0) (o : Obs) : ℝ :=
  observerStatePrice T O l o + familyBill (T.E l) (T.C l) /
    (T.protocol.kernel (T.E l) ∘ₘ μ.map T.protocol.enter).real
      (T.protocol.completeRecords T.decode)

omit [∀ a, Nonempty (D a)] [Fintype Q] in
theorem record_region_price [Finite Q]
    (entry_zero : T.protocol.entry = fun _ ↦ 0)
    (exit_H : T.protocol.exit = fun _ ↦ (T.H : WithTop ℝ≥0)) (l : ℝ≥0) :
    (T.protocol.kernel (T.E l) ∘ₘ μ.map T.protocol.enter).real (readRegion T l)ᶜ ≤
      familyBill (T.E l) (T.C l) := by
  obtain ⟨good,hm,hp,_,hread,_⟩ := transfer_event T l
  have hr : MeasurableSet (readRegion T l) := profileRegion_measurable _ _ _ _ _ _
  rw [actualRecord_law (T.E l) T.protocol,
    map_measureReal_apply (actualRecord_measurable (T.E l) T.protocol) hr.compl]
  have hs : (actualRecord (T.E l) T.protocol) ⁻¹' (readRegion T l)ᶜ ⊆ goodᶜ := by
    intro ω hω hg
    apply hω
    intro q
    change |recordActivity (T.player q) (T.time q).val.toNNReal (T.port q)
      (actualRecord (T.E l) T.protocol ω)/T.chi-referenceReads T l q| ≤ referenceErrors T l q
    rw [recordActivity_actual (T.E l) T.protocol
      (Real.toNNReal_le_iff_le_coe.mpr (T.time q).property.2) entry_zero exit_H]
    exact normalized_profile_error T q (hread ω hg q)
  have hh := measureReal_mono (μ := μ) hs
  have hc := probReal_add_probReal_compl (μ := μ) hm
  linarith

omit [∀ a, Nonempty (D a)] in
theorem observer_reference_price (O : BoundedReadObservers Q Obs)
    (entry_zero : T.protocol.entry = fun _ ↦ 0)
    (exit_H : T.protocol.exit = fun _ ↦ (T.H : WithTop ℝ≥0)) (l : ℝ≥0) (o : Obs) :
    |(∫ r, transferObserver T O o r ∂(T.protocol.completedMeasure (T.E l)
        (μ.map T.protocol.enter) T.decode))-O.observe o (referenceReads T l)| ≤
      observerTotalPrice T O l o := by
  let ρ := T.protocol.kernel (T.E l) ∘ₘ μ.map T.protocol.enter
  have hσ := T.protocol.completed_probability (T.E l) (μ.map T.protocol.enter)
    T.decode (T.positive l)
  have hr : MeasurableSet (readRegion T l) := profileRegion_measurable _ _ _ _ _ _
  have he : 0 ≤ observerStatePrice T O l o :=
    Finset.sum_nonneg (fun q _ ↦ mul_nonneg (O.weight_nonneg o q) (le_max_left _ _))
  exact expectation_from_event (T.protocol.completedMeasure (T.E l)
    (μ.map T.protocol.enter) T.decode) (transferObserver T O o)
    (recordObserver_measurable _ _ _ _ _ _) (fun r ↦ O.bounded o _)
    (O.bounded o _) he (readRegion T l) hr
    (conditional_failure ρ (T.protocol.completeRecords T.decode) (readRegion T l)ᶜ
      (T.protocol.completeRecords_measurable T.decode) (T.positive l)
      (record_region_price T entry_zero exit_H l))
    (fun r hr ↦ recordObserver_error O _ _ _ _ _ _ o hr)

end
end MindFormal.A654StandardsWhole
