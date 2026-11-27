import MindFormal.Example.GroupsTrade.Conditional
import MindFormal.Run.GroupsWorld.FiniteTradeBound
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The prepared heterogeneous primitive case instantiates the universal
native ledger certificate. Both arms keep every noisy coordinate, writer,
native clock and strictly past action return through the endpoint. -/

namespace MindFormal.GroupsTrade
noncomputable section
open GroupsWorld Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

def ticket : TradeTicket (fun _ : Bool ↦ 12) :=
  ⟨false, 1/4, 0, true, fun _ ↦ 0, fun _ ↦ 0⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {initialTarget : Bool}

def nativeExperiment (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (L : r.Regulator) : NativeExperiment (A := Bool) (N := fun _ ↦ 12) (n := fun _ ↦ 2)
      (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB :=
  .primitive (group initialTarget) r L

def protocol (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (L : r.Regulator) : NativeTradeProtocol L.observed where
  cut k _ := if k = 0 then 0 else endpoint
  cut_measurable _ := measurable_const
  cut_stopping _ := isStoppingTime_const _ _
  cut_monotone ω := by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      simp only [hi, hj, ite_true, le_refl]
    · by_cases hi : i = 0
      · simp only [hi, hj, ite_true, ite_false]
        exact zero_le
      · simp only [hi, hj, ite_false, le_refl]
  book k _ := if k = 0 then [ticket] else []
  chronological k _ := by split_ifs <;> simp
  ticket_window k ω o ho := by
    by_cases hk : k = 0
    · subst k
      simp only [ite_true, List.mem_singleton] at ho
      subst o
      exact ⟨le_rfl, zero_le⟩
    · simp only [hk, ite_false, List.not_mem_nil] at ho
  initial _ := ⟨initialTarget, fun a ↦ if a then 1 else 0⟩
  funded ω a := by cases a <;> norm_num

def observedCoding (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (L : r.Regulator) (c : r.InputCoding) : L.observed.InputCoding :=
  ⟨c.bits, c.decode, c.measurable_bits, c.measurable_decode, c.identifies⟩

theorem opening_margin (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (L : r.Regulator) (H : ℝ≥0) (ω : Ω) (a : Bool)
    (hi : r.path a 0 ω = (prepared a).val) :
    L.observed.RaceMargin H ω a false 0 0 0 0 := by
  have hrel : L.observed.nativeRelease H ω a false 0 = 0 := by
    change max ((L.observed.nativeSchedule H ω a false).release 0) (0 : ℝ) = 0
    rw [(L.observed.nativeSchedule H ω a false).initial_release]
    exact max_self 0
  refine ⟨hrel.le, H.coe_nonneg, ?_, ?_, ?_⟩
  · intro t ht hlt j
    rw [hrel] at ht
    linarith
  · change 0 ≤ (trader a).reads.guards false
      ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0) 0
    rw [opening_physical r H ω a hi]
    exact prepared_qualifies a false
  · intro t ht j hj _hq
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    constructor
    · change 0 ≤ (trader a).reads.guards false
        ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0) 0
      rw [opening_physical r H ω a hi]
      exact prepared_qualifies a false
    · change (trader a).reads.scores false
          ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0) j <
        (trader a).reads.scores false
          ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0) 0
      rw [opening_physical r H ω a hi, prepared_scores, prepared_scores]
      simp only [ite_eq_right hj, ite_true]
      cases a <;> norm_num [epsilon]

theorem protection (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (L : r.Regulator) (failed : ℕ → Set Ω) : (protocol r L).Certified failed := by
  intro k ω _hf o ho hs
  by_cases hk : k = 0
  · subst k
    have he : o = ticket := by simpa only [protocol, ite_true, List.mem_singleton] using ho
    subst o
    exact Bool.noConfusion hs
  · simp only [protocol, hk, ite_false, List.not_mem_nil] at ho

def badPreparation (r : Continuation (hB := hB) (initialTarget := initialTarget)) : Set Ω :=
  {ω | ¬ ∀ a, r.path a 0 ω = (prepared a).val}

theorem badPreparation_zero (r : Continuation (hB := hB) (initialTarget := initialTarget)) :
    μ.real (badPreparation r) = 0 := by
  have h := r.initial
  change ∀ᵐ ω ∂μ, ∀ a, r.path a 0 ω = (prepared a).val at h
  rw [Measure.real, badPreparation, ae_iff.mp h]
  rfl

abbrev EnteringState := Bool → MindState (Fin 12) 2 Unit Unit

def entering (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (ω : Ω) : EnteringState := fun a ↦ r.path a 0 ω

theorem entering_measurable (r : Continuation (hB := hB) (initialTarget := initialTarget)) :
    Measurable (entering r) := Measurable.of_eval fun a ↦
  ((r.adapted a 0).mono (ℱ.le 0)).measurable

def finiteOpportunities (r : Continuation (hB := hB) (initialTarget := false))
    (L : r.Regulator) (c : r.InputCoding) :
    (protocol r L).FiniteOpportunities (X := EnteringState) (Mark := Unit) 1 (fun _ ↦ 1) where
  failed _ := badPreparation r
  accumulated _ _ _ := fun _ h ↦ h
  no_reverse k _hk ω hf := protection r L (fun _ ↦ badPreparation r) k ω hf
  coding := observedCoding r L c
  enter _ := entering r
  enter_default := 0
  enter_known k hk := by
    have hk0 : k = 0 := by omega
    subst k
    intro t
    simp only [protocol, ite_true, WithTop.coe_zero, zero_le, ite_true]
    have hm (a : Bool) : Measurable[ℱ t] (fun ω ↦ r.path a 0 ω) :=
      ((r.adapted a 0).mono (ℱ.mono bot_le)).measurable
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.of_eval hm
  marks _ _ := ()
  success _ := opportunity
  entryBefore := true
  deadlineClosed := true
  enter_measurable _ _ := entering_measurable r
  marks_measurable _ _ := measurable_const
  success_measurable _ _ := measurable_opportunity
  survivor_at_entry k hk := by
    have hk0 : k = 0 := by omega
    subst k
    have heq : certifiedSurvivor (protocol r L).owner (fun _ ↦ badPreparation r) true 0 =
        entering r ⁻¹' {z : EnteringState | ∀ a, z a = (prepared a).val} := by
      ext ω
      simp [certifiedSurvivor, NativeTradeProtocol.owner, NativeTradeProtocol.state,
        protocol, badPreparation, entering]
    rw [heq]
    apply (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap (entering r) inferInstance] (entering r))
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun a ↦
      measurableSet_eq_fun (measurable_pi_apply a) measurable_const
  native_margins k hk ω hf _hs := by
    have hk0 : k = 0 := by omega
    subst k
    have hi : ∀ a, r.path a 0 ω = (prepared a).val := by
      simpa only [badPreparation, mem_ofPred_eq, not_not] using hf
    refine ⟨⟨[], ticket, [], rfl, rfl, rfl, by norm_num [ticket], ?_, ?_⟩⟩
    · intro _
      norm_num [TradeTicket.run, NativeTradeProtocol.state, protocol, ticket]
    · intro a
      exact ⟨0, 0, le_rfl, opening_margin r L endpoint ω a (hi a)⟩
  hazard_range _ _ := ⟨by norm_num, le_rfl⟩
  lower k hk := by
    have hk0 : k = 0 := by omega
    subst k
    have h := actual_opportunity_conditional r L c (entering_measurable r)
    filter_upwards [h] with ω hω _hsurv
    exact hω.ge

def finiteProtection (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (L : r.Regulator) : (protocol r L).FiniteProtection 1 where
  failed _ := badPreparation r
  accumulated _ _ _ := fun _ h ↦ h
  no_reverse k _hk ω hf := protection r L (fun _ ↦ badPreparation r) k ω hf

theorem ticket_assents_iff
    (r : Continuation (hB := hB) (initialTarget := initialTarget)) (L : r.Regulator)
    (ω : Ω) : ticket.Assents L.observed endpoint ω ↔
      ∀ a, ((actualHistories r endpoint ω a).val 0) = (0, Sum.inl 0) := by
  constructor
  · intro h a
    obtain ⟨t, ht, ht', he⟩ := h a
    have ht0 : t = 0 := le_antisymm ht' ht
    change (L.observed.records endpoint ω a false).val.val 0 = (t, Sum.inl 0) at he
    rw [L.records_identify] at he
    simpa only [ht0, actualHistories] using he
  · intro h a
    exact ⟨0, le_rfl, le_rfl, h a⟩

theorem protocol_owner_one
    (r : Continuation (hB := hB) (initialTarget := initialTarget)) (L : r.Regulator)
    (ω : Ω) : (protocol r L).owner 1 ω =
      if initialTarget then true else
        if ticket.Assents L.observed endpoint ω then true else false := by
  change (ticket.settle L.observed endpoint ω
    ⟨initialTarget, fun a ↦ if a then 1 else 0⟩).owner = _
  cases initialTarget <;> by_cases hs : ticket.Assents L.observed endpoint ω <;>
    dsimp only [ticket] at hs <;>
    norm_num [TradeTicket.settle, TradeTicket.Legal, ticket, hs]

theorem measurable_protocol_owner
    (r : Continuation (hB := hB) (initialTarget := initialTarget)) (L : r.Regulator) :
    Measurable ((protocol r L).owner 1) := by
  have hm : MeasurableSet {ω | ticket.Assents L.observed endpoint ω} := by
    simp_rw [ticket_assents_iff r L]
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    have he : Measurable (fun h : Histories ↦ (h a).val 0) :=
      (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (measurable_pi_apply a))
    exact (he.comp (measurable_actualHistories r endpoint)) (measurableSet_singleton _)
  have he : (protocol r L).owner 1 = fun ω ↦ if initialTarget then true else
      if ticket.Assents L.observed endpoint ω then true else false :=
    funext (protocol_owner_one r L)
  rw [he]
  cases initialTarget
  · simp only [Bool.false_eq_true, ite_false]
    exact Measurable.ite hm measurable_const measurable_const
  · simp only [ite_true]
    exact measurable_const

theorem prepared_protocol_owner
    (r : Continuation (hB := hB) (initialTarget := initialTarget)) (L : r.Regulator) :
    ∀ᵐ ω ∂μ, (protocol r L).owner 1 ω = true := by
  filter_upwards [r.initial] with ω hi
  rw [protocol_owner_one]
  cases initialTarget
  · have ha : ticket.Assents L.observed endpoint ω := by
      intro a
      obtain ⟨t, ht, he⟩ := (opening_margin r L endpoint ω a (hi a)).native_mark L.observed
      exact ⟨t, ht.1, ht.2, he⟩
    simp only [Bool.false_eq_true, ite_false, ha, ite_true]
  · rfl

theorem prepared_protocol_cash
    (r : Continuation (hB := hB) (initialTarget := false)) (L : r.Regulator) :
    ∀ᵐ ω ∂μ, ((protocol r L).state 1 ω).cash false = 1/4 ∧
      ((protocol r L).state 1 ω).cash true = 3/4 := by
  filter_upwards [r.initial] with ω hi
  have ha : ticket.Assents L.observed endpoint ω := by
    intro a
    obtain ⟨t, ht, he⟩ := (opening_margin r L endpoint ω a (hi a)).native_mark L.observed
    exact ⟨t, ht.1, ht.2, he⟩
  change (ticket.settle L.observed endpoint ω
      ⟨false, fun a ↦ if a then 1 else 0⟩).cash false = _ ∧
    (ticket.settle L.observed endpoint ω
      ⟨false, fun a ↦ if a then 1 else 0⟩).cash true = _
  dsimp only [ticket] at ha
  norm_num [TradeTicket.settle, TradeTicket.Legal, ticket, ha]

end
end MindFormal.GroupsTrade
