import MindFormal.Example.GroupsTrade.Ledger
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The opportunity is a measurable read of the actual finite offer
record. Its conditional probability is one on the prepared experiment,
for any declared entering information. Both ownership arms keep the same
native marks; the nonowner's invalid assent is not erased. -/

namespace MindFormal.GroupsTrade
noncomputable section
open GroupsWorld Set MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev Record := OfferRecord Bool (fun _ ↦ 12) (fun _ ↦ 2)
  (fun _ ↦ Unit) (fun _ ↦ Unit) Unit

def opportunity : Set Record := {z |
  (z.2.2.1 1 false false 0).2 = Sum.inl 0 ∧
  (z.2.2.1 1 true false 0).2 = Sum.inl 0}

theorem measurable_opportunity : MeasurableSet opportunity := by
  have hm (a : Bool) : Measurable (fun z : Record ↦ (z.2.2.1 1 a false 0).2) :=
    by
      have h0 : Measurable (fun z : Record ↦ z.2.2.1) := measurable_snd.snd.fst
      have h1 := (measurable_pi_apply (1 : ℕ)).comp h0
      have h2 := (measurable_pi_apply a).comp h1
      have h3 := (measurable_pi_apply false).comp h2
      exact ((measurable_pi_apply (0 : ℕ)).comp h3).snd
  exact (hm false (measurableSet_singleton _)).inter (hm true (measurableSet_singleton _))

theorem offer_endpoint : offerTime 0 (endpoint : WithTop ℝ≥0) 1 = endpoint := by
  rw [offerTime, clockStop_coe, zero_add, min_eq_right]
  apply NNReal.coe_le_coe.mp
  norm_num [endpoint]

theorem entry_assent_slot :
    encounterSlot 0 (endpoint : WithTop ℝ≥0) true true
      ((0, Sum.inl 0) : ActionSlot (Fin 12)) = (0, Sum.inl 0) := by
  simp [encounterSlot, slotTime]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {initialTarget : Bool}

theorem actual_opportunity (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (L : r.Regulator) :
    ∀ᵐ ω ∂μ, r.offerRecord L (fun _ ↦ 0) (fun _ ↦ endpoint)
      (fun _ ↦ ()) true true ω ∈ opportunity := by
  filter_upwards [actual_two_clocks r] with ω hω
  dsimp only [opportunity, PrimitiveGroup.NativeContinuation.offerRecord]
  simp only [Set.mem_ofPred_eq, Nat.cast_one]
  change (encounterSlot 0 endpoint true true
      ((r.records (offerTime 0 endpoint 1) ω false false).val.val 0)).2 = Sum.inl 0 ∧
    (encounterSlot 0 endpoint true true
      ((r.records (offerTime 0 endpoint 1) ω true false).val.val 0)).2 = Sum.inl 0
  rw [offer_endpoint, (hω false false).1, (hω true false).1, entry_assent_slot]
  exact ⟨rfl, rfl⟩

theorem actual_opportunity_conditional {X : Type*} [MeasurableSpace X]
    (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (L : r.Regulator) (c : r.InputCoding) {enter : Ω → X} (he : Measurable enter) :
    ∀ᵐ ω ∂μ, (r.offerKernel L c enter (fun _ ↦ 0) (fun _ ↦ endpoint)
      (fun _ ↦ ()) true true (enter ω)).real opportunity = 1 := by
  let Q := r.offerCode L c (fun _ ↦ 0) (fun _ ↦ endpoint) (fun _ ↦ ())
  let D : OfferCode Bool (fun _ ↦ 12) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) Unit → Record := decodeOffer c.decode true true
  have hid : D ∘ Q = r.offerRecord L (fun _ ↦ 0) (fun _ ↦ endpoint)
      (fun _ ↦ ()) true true := r.decodeOffer_identifies L c _ _ _ _ _
  have hQ : Measurable Q := r.measurable_offerCode L c
    measurable_const measurable_const measurable_const
  have hD : Measurable D := measurable_decodeOffer c.measurable_decode _ _
  have hhit : ∀ᵐ ω ∂μ, D (Q ω) ∈ opportunity := by
    change ∀ᵐ ω ∂μ, (D ∘ Q) ω ∈ opportunity
    rw [hid]
    exact actual_opportunity r L
  have hi : ((D ∘ Q) ⁻¹' opportunity).indicator (1 : Ω → ℝ) =ᵐ[μ] (1 : Ω → ℝ) := by
    filter_upwards [hhit] with ω hω
    exact indicator_of_mem (show ω ∈ (D ∘ Q) ⁻¹' opportunity from hω) _
  have hCE := condExp_congr_ae (m := MeasurableSpace.comap enter inferInstance) hi
  have hconst : μ[(1 : Ω → ℝ) | MeasurableSpace.comap enter inferInstance] =
      (1 : Ω → ℝ) := by
    simpa only [Pi.one_def] using condExp_const (μ := μ) he.comap_le (1 : ℝ)
  rw [hconst] at hCE
  have hK := recordKernel_conditional_set (μ := μ) he hQ hD measurable_opportunity
  filter_upwards [hK, hCE] with ω hKω hCEω
  exact hKω.symm.trans hCEω

theorem two_arm_owner_TV
    (r : Continuation (hB := hB) (initialTarget := false))
    (s : Continuation (hB := hB) (initialTarget := true)) :
    Page.totalVariation
      (μ.map (fun ω ↦ ledgerOwner false (actualHistories r endpoint ω)))
      (μ.map (fun ω ↦ ledgerOwner true (actualHistories s endpoint ω))) = 0 := by
  have hr : μ.map (fun ω ↦ ledgerOwner false (actualHistories r endpoint ω)) =
      Measure.dirac true := by
    rw [Measure.map_congr (actual_owner r)]
    simp
  have hs : μ.map (fun ω ↦ ledgerOwner true (actualHistories s endpoint ω)) =
      Measure.dirac true := by
    rw [Measure.map_congr (actual_owner s)]
    simp
  rw [hr, hs]
  obtain ⟨hupper, hlower⟩ := Page.totalVariation_attained
    (Measure.dirac true) (Measure.dirac true)
  simpa only [sub_self, abs_zero] using hupper

end
end MindFormal.GroupsTrade
