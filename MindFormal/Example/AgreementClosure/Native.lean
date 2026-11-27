import MindFormal.Example.AgreementClosure.World
import MindFormal.Run.GroupsWorld.NativeTrade
import MindFormal.Run.SparseAgreement.FirstHit
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AgreementClosure.RareNative
noncomputable section
open GroupsWorld GroupsTrade Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {j : ContractPresentation.Coord}

abbrev Continuation := PrimitiveGroup.NativeContinuation (group hB j) hB

theorem opening_physical (r : Continuation (hB := hB) (j := j))
    (H : ℝ≥0) (ω : Ω) (a : Bool) (hi : r.path a 0 ω = (prepared a).val) :
    (retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0 = prepared a := by
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨le_rfl, H.coe_nonneg⟩]
  change physicalRetract (r.path a (Real.toNNReal 0) ω) = prepared a
  rw [Real.toNNReal_zero, hi]
  exact Subtype.ext (physicalRetract_of_physical (prepared a).property)

theorem opening_margin (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (H : ℝ≥0) (ω : Ω) (a : Bool) (hi : r.path a 0 ω = (prepared a).val) :
    L.observed.RaceMargin H ω a false 0 0 0 0 := by
  have hrel : L.observed.nativeRelease H ω a false 0 = 0 := by
    change max ((L.observed.nativeSchedule H ω a false).release 0) (0 : ℝ) = 0
    rw [(L.observed.nativeSchedule H ω a false).initial_release]
    exact max_self 0
  refine ⟨hrel.le, H.coe_nonneg, ?_, ?_, ?_⟩
  · intro t ht hlt i
    rw [hrel] at ht
    linarith
  · change 0 ≤ (trader a).reads.guards false
      ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0) 0
    rw [opening_physical r H ω a hi]
    exact prepared_qualifies a false
  · intro t ht i hi' _hq
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    constructor
    · change 0 ≤ (trader a).reads.guards false
        ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0) 0
      rw [opening_physical r H ω a hi]
      exact prepared_qualifies a false
    · change (trader a).reads.scores false
          ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0) i <
        (trader a).reads.scores false
          ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0) 0
      rw [opening_physical r H ω a hi, prepared_scores, prepared_scores]
      simp only [ite_eq_right hi', ite_true]
      cases a <;> norm_num [epsilon]

def experiment (r : Continuation (hB := hB) (j := j)) (L : r.Regulator) :
    NativeExperiment (A := Bool) (N := fun _ ↦ 12) (n := fun _ ↦ 2)
      (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB := .primitive (group hB j) r L

def ticket (k : ℕ) : TradeTicket (fun _ : Bool ↦ 12) :=
  ⟨false, 1/4, k + 1, true, fun _ ↦ 0, fun _ ↦ 0⟩

def initialHolding : GoodHolding := ⟨false, fun a ↦ if a then 1 else 0⟩
def paidHolding : GoodHolding := ⟨true, fun a ↦ if a then 3/4 else 1/4⟩

def protocol (r : Continuation (hB := hB) (j := j)) (L : r.Regulator) :
    NativeTradeProtocol L.observed where
  cut k _ := k
  cut_measurable _ := measurable_const
  cut_stopping _ := isStoppingTime_const _ _
  cut_monotone _ := by
    intro i k hik
    change (i : ℝ≥0) ≤ k
    exact_mod_cast hik
  book k ω := if ω ∈ meeting B j k then [ticket k] else []
  chronological _ _ := by split_ifs <;> simp
  ticket_window k ω o ho := by
    by_cases hk : ω ∈ meeting B j k
    · simp only [hk, ite_true, List.mem_singleton] at ho
      subst o
      exact ⟨by simp [ticket], by simp [ticket]⟩
    · simp only [hk, ite_false, List.not_mem_nil] at ho
  initial _ := initialHolding
  funded _ a := by cases a <;> norm_num [initialHolding]

theorem no_reverse (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (k : ℕ) (ω : Ω) :
    TradeTicket.NoReverse L.observed ((k + 1 : ℕ) : ℝ≥0) ω ((protocol r L).book k ω) := by
  intro o ho hs
  by_cases hk : ω ∈ meeting B j k
  · have he : o = ticket k := by simpa only [protocol, hk, ite_true, List.mem_singleton] using ho
    subst o
    exact Bool.noConfusion hs
  · simp only [protocol, hk, ite_false, List.not_mem_nil] at ho

theorem assents (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (k : ℕ) (ω : Ω) (hi : ∀ a, r.path a 0 ω = (prepared a).val) :
    (ticket k).Assents L.observed ((k + 1 : ℕ) : ℝ≥0) ω := by
  intro a
  obtain ⟨t, ht, he⟩ :=
    (opening_margin r L ((k + 1 : ℕ) : ℝ≥0) ω a (hi a)).native_mark L.observed
  exact ⟨t, ht.1, ht.2.trans (ticket k).time.coe_nonneg, he⟩

theorem state_formula (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (ω : Ω) (hi : ∀ a, r.path a 0 ω = (prepared a).val) (m : ℕ) :
    (protocol r L).state m ω =
      if ω ∈ noMeeting B j m then initialHolding else paidHolding := by
  induction m with
  | zero => simp [NativeTradeProtocol.state, protocol, noMeeting]
  | succ m ih =>
    rw [NativeTradeProtocol.state, ih, noMeeting_step]
    by_cases hn : ω ∈ noMeeting B j m <;> by_cases hm : ω ∈ meeting B j m
    · have ha := assents r L m ω hi
      simp only [Nat.cast_add, Nat.cast_one, ticket] at ha
      norm_num [protocol, hn, hm, TradeTicket.run, TradeTicket.settle, TradeTicket.Legal,
        ticket, initialHolding, paidHolding, ha]
      funext a
      cases a <;> norm_num
    · simp [protocol, hn, hm, TradeTicket.run]
    · simp [protocol, hn, hm, TradeTicket.run, TradeTicket.settle, TradeTicket.Legal,
        ticket, paidHolding]
    · simp [protocol, hn, hm, TradeTicket.run]

theorem opportunity (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (k : ℕ) (ω : Ω) (hi : ∀ a, r.path a 0 ω = (prepared a).val)
    (hm : ω ∈ meeting B j k) :
    Nonempty (TradeTicket.Opportunity L.observed ((k + 1 : ℕ) : ℝ≥0) ω
      ((protocol r L).book k ω) ((protocol r L).state k ω)) := by
  refine ⟨⟨[], ticket k, [], by simp [protocol, hm], rfl, rfl,
    by norm_num [ticket], ?_, ?_⟩⟩
  · intro hs
    rw [TradeTicket.run, List.foldl_nil, state_formula r L ω hi k] at hs ⊢
    by_cases hn : ω ∈ noMeeting B j k
    · norm_num [hn, initialHolding, ticket]
    · simp [hn, paidHolding] at hs
  · intro a
    exact ⟨0, 0, by simp [ticket], opening_margin r L _ ω a (hi a)⟩

end
end MindFormal.AgreementClosure.RareNative
