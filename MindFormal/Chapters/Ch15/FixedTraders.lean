import MindFormal.Equations.RationalMind
import MindFormal.Run.SupportRecords
import MindFormal.Chapters.Ch15.MatchedPrice
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- The two traders use one admitted active coefficient system. Both value
kinds and every noise block operate, gain responds to surprise, and the
native read has positive activity sensitivity and opposite value weights. -/
def fixedTraderData : RationalMind 3 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/10
  β := 1/2
  η := ![1,2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1/10
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1/10
  gainCap := 1
  sensed := Finset.univ
  primary := {0}
  attentionActivity := 1
  attentionValue := fun b _ ↦ ![1,-1] b
  outputActivity := 1
  outputValue := fun b _ ↦ ![1,-1] b
  outputs := fun _ ↦ true
  awarenessBar := 1/20
  attentionBar := 1/20
  actionBar := 100
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 0
  schedule := []

theorem fixedTraderData_admissible : fixedTraderData.Admissible := by
  constructor <;> norm_num [fixedTraderData, Fin.forall_fin_succ]

def fixedTraderInstance : EquationInstance 3 2 Unit Unit Unit :=
  fixedTraderData.toInstance fixedTraderData_admissible 1

def fixedReservation (buyer : Bool) : ℝ := if buyer then 5/2 else 1/2
def fixedOpening (quote : Bool) : ℝ := if quote then 2 else 1
def offeredMoney (quote : Bool) : Fin 3 := if quote then 2 else 1

/-- The learned bank, links and traces are identical across openings.
Only the offered money content joins the good in the current query.
The fixed good forecasts are the two reservation amounts. -/
def fixedTraderState (buyer quote : Bool) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 1/4
    | .inr (.inl i) => if i = 0 ∨ i = offeredMoney quote then 100 else 0
    | .inr (.inr (.inl (i,b,_))) =>
        if b = 0 then (if i = 0 then fixedReservation buyer else (i : ℝ)) else 0
    | .inr (.inr (.inr _)) => 1,
    by constructor <;> intros <;> simp only [mindActivity, mindTrace] <;> positivity⟩

theorem fixed_trader_preparation :
    InstanceAdmission fixedTraderInstance ∧
    fixedTraderInstance.gain 0 < fixedTraderInstance.gain (fun _ _ ↦ 1) ∧
    (∀ buyer quote i b a,
      mindValue (fixedTraderState buyer quote).val i b a =
        mindValue (fixedTraderState buyer false).val i b a) ∧
    (∀ quote, fixedReservation false < fixedOpening quote ∧
      fixedOpening quote < fixedReservation true) ∧
    (∀ buyer quote,
      fixedTraderInstance.reads.output (physicalReadState 0 (fixedTraderState buyer quote)) -
        fixedTraderInstance.reads.output
          (physicalReadState (offeredMoney quote) (fixedTraderState buyer quote)) =
          fixedReservation buyer - fixedOpening quote) := by
  refine ⟨RationalMind.admission _ fixedTraderData_admissible zero_lt_one, ?_, ?_, ?_, ?_⟩
  · norm_num [fixedTraderInstance, RationalMind.toInstance, fixedTraderData]
  · intros; rfl
  · intro quote; cases quote <;> norm_num [fixedReservation, fixedOpening]
  · intro buyer quote
    cases buyer <;> cases quote <;>
      norm_num [fixedTraderInstance, RationalMind.toInstance, fixedTraderData,
        RationalMind.readMap, linearRead_apply, physicalReadState, fixedTraderState,
        mindActivity, mindValue, offeredMoney, fixedReservation, fixedOpening,
        Fin.sum_univ_succ]

/-- Immediate assent is proved for every native search through the
prepared physical state, with no path estimate or supplied winner. -/
theorem fixed_trader_onset (buyer quote : Bool) (H : ℝ) (hH : 0 ≤ H)
    (path : ℝ → PhysicalState 3 2 Unit Unit)
    (h0 : path 0 = fixedTraderState buyer quote)
    (reads : PhysicalNativeReads 3 2 Unit) (hreads : reads = fixedTraderInstance.reads)
    (search : NativeSearch
      (fun t ↦ reads.guards false (path t))
      (fun t ↦ reads.scores false (path t)) 0 H) :
    search.event = some (0, if buyer then 0 else offeredMoney quote) := by
  subst reads
  apply (native_release_iff search hH _).mpr
  rw [h0]
  cases buyer <;> cases quote <;>
    norm_num [fixedTraderInstance, RationalMind.toInstance, fixedTraderData,
      PhysicalNativeReads.guards, PhysicalNativeReads.scores, RationalMind.readMap,
      linearRead_apply, physicalReadState, fixedTraderState, mindActivity, mindValue,
      offeredMoney, fixedReservation, fixedOpening, Fin.sum_univ_succ,
      Fin.forall_fin_succ]

/-- The source's fixed-trader pair at the actual native level. The quantifier
ranges over every experiment on these data and starts. No experiment is
built, no Brownian path is selected, and no act or chance is a premise. -/
theorem fixed_reservation_native_pair {Ω : Type*} [MeasurableSpace Ω]
    (E : Bool → Bool → StateExperiment Ω 3 2 Unit Unit Unit)
    (hmind : ∀ buyer quote, (E buyer quote).mind = fixedTraderInstance)
    (hstart : ∀ buyer quote z,
      (E buyer quote).start.state z = fixedTraderState buyer quote) (H : ℝ≥0) :
    (∀ buyer quote z, (E buyer quote).supportRecord H false 0 z =
      (0, Sum.inl (if buyer then 0 else offeredMoney quote))) ∧
    (∀ quote z,
      (if (E true quote).supportRecord H false 0 z = (0,Sum.inl 0) ∧
        (E false quote).supportRecord H false 0 z = (0,Sum.inl (offeredMoney quote))
      then fixedOpening quote else 0) = fixedOpening quote) ∧
    fixedOpening false < fixedOpening true := by
  have hact (buyer quote : Bool) (z : Ω) :
      (E buyer quote).supportRecord H false 0 z =
        (0, Sum.inl (if buyer then 0 else offeredMoney quote)) := by
    let G := (E buyer quote).supportHistory z
    let S := G.native H false
    have hp : G.realPath 0 = fixedTraderState buyer quote := by
      apply Subtype.ext
      change G.state 0 = _
      rw [physicalGlobal_state_zero]
      exact congrArg Subtype.val (hstart buyer quote z)
    have hreads : G.reads = fixedTraderInstance.reads := by
      change (E buyer quote).mind.reads = _
      rw [hmind buyer quote]
    apply ((E buyer quote).support_record_event_iff H false 0 z 0 _).mpr
    exact ((S.search 0).reindex_event rfl rfl S.initial_release).symm.trans
      (fixed_trader_onset buyer quote H H.coe_nonneg G.realPath hp G.reads hreads
        ((S.search 0).reindex rfl rfl S.initial_release))
  refine ⟨hact, ?_, by norm_num [fixedOpening]⟩
  intro quote z
  rw [hact true quote z, hact false quote z]
  simp

end
end MindFormal.Transactions
