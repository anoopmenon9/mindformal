import MindFormal.Example.ContractPresentation.CounterStates
import MindFormal.Example.ContractPresentation.Targets
import MindFormal.Run.SupportHistory

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Conditioned learned preparations of the installed complete noisy contract
mind. Content 2 represents the same numerical offer, 1/4, in both worlds.
The installed signed column is allowed to differ. No acquisition history or
constant continuation of that column is asserted. -/
namespace MindFormal.ContractCompletion
noncomputable section
open Set MeasureTheory RetainedClock
open ContractPresentation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def learnedStart (negative : Bool) (z : ℝ) (hz : 0 ≤ z) : PhysicalState 12 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if j=2 then
        (if i=0 then (if negative then -1 else 1) else
          if negative ∧ i=3 then 3 else 0) else 0
    | .inr (.inl i) => if i=0 ∨ i=1 then 1/5 else if i=2 then z else 0
    | .inr (.inr (.inl (i,b,_))) => if i=0 ∧ b=0 then 1/5 else 0
    | .inr (.inr (.inr (i,_))) => if i=0 ∨ i=1 then 1/5 else 0,
   by constructor
      · intro i; simp only [mindActivity]; split_ifs <;> positivity
      · intro i l; simp only [mindTrace]; split_ifs <;> norm_num⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def learnedExperiment (ε : ℝ) (hε : 0 < ε) (negative : Bool) (z : ℝ) (hz : 0 ≤ z)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 12 2 Unit Unit Coord :=
  { experiment ε hε false true G hG with
    start := ⟨fun _ ↦ learnedStart negative z hz,measurable_const⟩
    start_sq := by
      change MemLp _ 2 G.μ
      let := G.probability
      exact memLp_const _ }

theorem learned_start (ε : ℝ) (hε : 0 < ε) (negative : Bool) (z : ℝ) (hz : 0 ≤ z)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((learnedExperiment ε hε negative z hz G hG).supportHistory ω).state 0 =
      (learnedStart negative z hz).val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem learned_scores (ε : ℝ) (hε : 0 < ε) (negative attention : Bool)
    (z : ℝ) (hz : 0 ≤ z) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (i : Fin 12) :
    let R := (learnedExperiment ε hε negative z hz G hG).supportHistory ω
    R.reads.scores attention (R.realPath 0) i =
      (if i=0 ∨ i=1 then 1/5 else if i=2 then z else 0)+
        (if attention then ε else 1)*(if i=0 then 1/5 else 0) := by
  let R := (learnedExperiment ε hε negative z hz G hG).supportHistory ω
  dsimp only
  cases attention
  · change (mind ε).reads.output _ = _
    rw [output_eq]
    change mindActivity (R.state 0) i+mindValue (R.state 0) i 0 ()-mindValue (R.state 0) i 1 () = _
    rw [learned_start]
    simp [learnedStart,mindActivity,mindValue]
  · change (mind ε).reads.attention _ = _
    rw [attention_eq]
    change mindActivity (R.state 0) i+ε*(mindValue (R.state 0) i 0 ()-mindValue (R.state 0) i 1 ()) = _
    rw [learned_start]
    simp [learnedStart,mindActivity,mindValue]

/-- Both IV and V are obtained from the full first-event certificate. The
carrier cannot win the opening race; no winner or focus calendar is an input. -/
theorem learned_first (ε : ℝ) (hε : 0 < ε) (negative attention : Bool)
    (z : ℝ) (hz : 0 ≤ z) (hzsmall : z ≤ 1/10)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    (learnedExperiment ε hε negative z hz G hG).supportRecord H attention 0 ω =
      (0,Sum.inl 0) := by
  let E := learnedExperiment ε hε negative z hz G hG
  let R := E.supportHistory ω
  have hguard : 0 ≤ R.reads.guards attention (R.realPath 0) 0 := by
    cases attention
    · change 0 ≤ if E.mind.reads.outputs 0 then
        R.reads.scores false (R.realPath 0) 0-E.mind.reads.actionBar else -1
      rw [show E.mind.reads.outputs 0 = true from (output_iff ε _).mpr (Or.inl rfl)]
      rw [ite_eq_left rfl,learned_scores]
      change 0 ≤ (1/5+(1:ℝ)*(1/5))-(3/10:ℚ)
      norm_num
    · change 0 ≤ min (mindActivity (R.state 0) 0-_)
        (R.reads.scores true (R.realPath 0) 0-_)
      rw [learned_start,learned_scores]
      change 0 ≤ min ((1/5:ℝ)-(1/20:ℚ)) ((1/5+ε*(1/5))-(1/10:ℚ))
      apply le_min
      · norm_num
      · norm_num
        linarith
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H attention).search 0) 0
    (L := 0) (U := 0) (by rw [(R.native H attention).initial_release]) H.coe_nonneg
    (fun s hs hlt j ↦ by rw [(R.native H attention).initial_release] at hs; linarith)
    hguard (by
      intro s hs j hj _
      have hs0 : s=0 := le_antisymm hs.2 hs.1
      subst s
      refine ⟨hguard,?_⟩
      rw [learned_scores,learned_scores]
      cases attention <;> norm_num [hj] <;> split_ifs <;> norm_num at * <;> linarith)
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  rw [E.support_record_eq,he]
  rfl

theorem learned_pulse_zero (ε : ℝ) (hε : 0 < ε) (negative : Bool)
    (z : ℝ) (hz : 0 ≤ z) (hzsmall : z ≤ 1/10)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((learnedExperiment ε hε negative z hz G hG).supportHistory ω).pulse 0 =
      fun i ↦ if i=0 then 1 else 0 := by
  let E := learnedExperiment ε hε negative z hz G hG
  let R := E.supportHistory ω
  have he := (E.support_record_event_iff 0 true 0 ω 0 0).mp
    (learned_first ε hε negative true z hz hzsmall G hG ω 0)
  have hp := native_schedule_held_pulse (R.native 0 true) 0 (m := 1)
    (by
      intro k hk
      have hk0 : k=0 := by omega
      subst k
      simpa using he)
    (t := 0) le_rfl (by simpa using (R.native 0 true).positive_pause)
  change nativeFocusPulse (R.native 0 true) 0 = _
  rw [hp]
  funext i
  simp [heldMode,eq_comm]

theorem learned_input_zero (ε : ℝ) (hε : 0 < ε) (negative : Bool)
    (z : ℝ) (hz : 0 ≤ z) (hzsmall : z ≤ 1/10)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (learnedExperiment ε hε negative z hz G hG).own.data.toPhysicalNoiseData.Good ω) :
    ((learnedExperiment ε hε negative z hz G hG).supportHistory ω).input 0 =
      presentation false true none := by
  let E := learnedExperiment ε hε negative z hz G hG
  let R := E.supportHistory ω
  let h := ((R.toFinite 0).coupledHistory false).val
  have hs : ((actionPast 0 h).val 0).2 = Sum.inr () := by
    change (if (E.supportRecord 0 false 0 ω).1<0
      then E.supportRecord 0 false 0 ω else emptyActionSlot (Fin 12)).2 = _
    rw [learned_first ε hε negative false z hz hzsmall]
    norm_num [emptyActionSlot]
  have hi : nextIndex (actionPast 0 h) ≤ 1 := by
    let : DecidableEq (Fin 12) := fun a b ↦ Classical.propDecidable (a=b)
    exact (Nat.find_min' (exists_empty _) hs).trans (by norm_num)
  have hm : returnMark (actionPast 0 h) = none := by rw [returnMark,ite_eq_left hi]
  change R.input 0 = _
  rw [physicalGlobal_input_eq R 0 0 (by simp)]
  unfold PhysicalWorld.input
  rw [max_self]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    presentation false true (returnMark (actionPast 0 h)) else 0) = _
  rw [ite_eq_left hω,hm]

end
end MindFormal.ContractCompletion
