import MindFormal.Chapters.Ch10.L82.NGWorld
import MindFormal.Equations.NativeComparison

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The actual initial check and focus, including their refractory prefix.
These conclusions use the constructed initial state and native first-hit
rules. No prescribed event, reset, quiet score or record is supplied. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem start_score (ε : ℝ) (hε : 0 < ε) (c : Bool) (i : Content) :
    (mind ε hε).reads.scores c start i=startActivity i := by
  cases c <;>
    simp [PhysicalNativeReads.scores,mind,PageFamily.mind,PageFamily.score,
      physicalReadState,start,startActivity,mindActivity,mindValue]

theorem start_guard_check (ε : ℝ) (hε : 0 < ε) (c : Bool) :
    0 ≤ (mind ε hε).reads.guards c start checkPort := by
  cases c <;>
    norm_num [PhysicalNativeReads.guards,mind,PageFamily.mind,PageFamily.score,
      physicalReadState,start,startActivity,mindActivity,mindValue,parameters,
      checkPort,thought,token,negativeWord,negativeThought,donePort]

theorem start_score_max (i : Content) : startActivity i ≤ startActivity checkPort := by
  norm_num [startActivity]
  split_ifs <;> norm_num

/-- Both clocks genuinely fire at zero. Other eligible attention labels
are ranked by their actual scores; fixed priority is used only for a tie. -/
theorem initial_native_check (ε : ℝ) (hε : 0 < ε)
    (P : PhysicalGlobalData 6 2 Unit Unit)
    (hstart : P.start=start) (hreads : P.reads=(mind ε hε).reads)
    (H : ℝ≥0) (c : Bool) :
    ((P.native H c).search 0).event=some (0,checkPort) := by
  have hp : P.realPath 0=start := by
    apply Subtype.ext
    exact (physicalGlobal_state_zero P).trans (congrArg Subtype.val hstart)
  apply (native_event_iff ((P.native H c).search 0) checkPort).2
  refine ⟨?_,H.coe_nonneg,?_,?_,?_,?_⟩
  · rw [(P.native H c).initial_release]
  · rw [hp,hreads]
    exact start_guard_check ε hε c
  · intro s hs hs0 j
    rw [(P.native H c).initial_release] at hs
    exact False.elim (not_lt_of_ge hs hs0)
  · intro j _
    rw [hp,hreads,start_score,start_score]
    exact start_score_max j
  · intro j _ _
    exact Fin.zero_le j

/-- A short horizon is a source-compatible finite corner: all later
searches are censored by the actual positive pause, not disabled. -/
theorem short_native_none (ε : ℝ) (hε : 0 < ε)
    (P : PhysicalGlobalData 6 2 Unit Unit)
    (hstart : P.start=start) (hreads : P.reads=(mind ε hε).reads)
    (hpause : P.pause=fun _ ↦ (1/5:ℝ))
    (H : ℝ≥0) (hH : (H:ℝ)<1/5) (c : Bool) (k : ℕ) :
    ((P.native H c).search (k+1)).event=none := by
  cases he : ((P.native H c).search (k+1)).event with
  | none => rfl
  | some p =>
    have hi := initial_native_check ε hε P hstart hreads H c
    have hs := native_event_separated (P.native H c) (by omega) hi he
    have ht := ((P.native H c).search (k+1)).attained p.1 p.2 he
    rw [hpause] at hs
    dsimp only at hs
    exact False.elim (by linarith [ht.2.1])

variable {Ω : Type*} [MeasurableSpace Ω]

theorem own_initial_event (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H R : ℝ≥0)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω) (c : Bool) :
    let E := experiment ε hε G hG H teachingEnd checkingEnd duration
    (E.supportHistory ω).finiteEvent R c 0=some (0,checkPort) := by
  dsimp only
  rw [← physicalGlobal_native_event]
  exact initial_native_check ε hε _ rfl rfl R c

theorem own_later_event_none (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H R : ℝ≥0) (hR : (R:ℝ)<1/5)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω) (c : Bool) (k : ℕ) :
    let E := experiment ε hε G hG H teachingEnd checkingEnd duration
    (E.supportHistory ω).finiteEvent R c (k+1)=none := by
  dsimp only
  rw [← physicalGlobal_native_event]
  exact short_native_none ε hε _ rfl rfl rfl R hR c k

theorem own_initial_record (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H R : ℝ≥0)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω) (c : Bool) :
    (experiment ε hε G hG H teachingEnd checkingEnd duration).supportRecord R c 0 ω =
      (0,Sum.inl checkPort) := by
  rw [StateExperiment.support_record_eq,physicalGlobal_native_event,
    own_initial_event]
  rfl

theorem own_later_record_empty (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H R : ℝ≥0) (hR : (R:ℝ)<1/5)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω) (c : Bool) (k : ℕ) :
    (experiment ε hε G hG H teachingEnd checkingEnd duration).supportRecord R c (k+1) ω =
      emptyActionSlot Content := by
  rw [StateExperiment.support_record_eq,physicalGlobal_native_event,
    own_later_event_none ε hε G hG H R hR]
  rfl

def singleCheck : FiniteActionHistory Content := recordAction (emptyHistory Content) 0 0 checkPort

theorem own_short_history (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H R : ℝ≥0) (hR : (R:ℝ)<1/5)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω) (c : Bool) :
    let E := experiment ε hε G hG H teachingEnd checkingEnd duration
    (((E.supportHistory ω).toFinite R).coupledHistory c).val=singleCheck := by
  dsimp only
  apply Subtype.ext
  funext k
  cases k with
  | zero =>
    change (experiment ε hε G hG H teachingEnd checkingEnd duration).supportRecord R c 0 ω=_
    rw [own_initial_record]
    simp [singleCheck,recordAction]
  | succ k =>
    change (experiment ε hε G hG H teachingEnd checkingEnd duration).supportRecord R c (k+1) ω=_
    rw [own_later_record_empty ε hε G hG H R hR]
    simp [singleCheck,recordAction,emptyHistory]

theorem own_first_focus (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H R : ℝ≥0) (hR : (R:ℝ)<1/5)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω)
    (t : ℝ) (ht : t ∈ Icc 0 (R:ℝ)) (i : Content) :
    let E := experiment ε hε G hG H teachingEnd checkingEnd duration
    (E.supportHistory ω).pulse t i=if i=checkPort then 1 else 0 := by
  dsimp only
  rw [physicalGlobal_pulse_eq _ R t ht,
    own_short_history ε hε G hG H R hR]
  have htρ : t<1/5 := ht.2.trans_lt hR
  have hpause : ((experiment ε hε G hG H teachingEnd checkingEnd duration).supportHistory ω).pause
      true=(1/5:ℝ) := rfl
  classical
  unfold historyPulse
  congr 1
  apply propext
  simp only [singleCheck,recordAction,emptyHistory,emptyActionSlot]
  constructor
  · rintro ⟨k,hk,_,_⟩
    by_cases hk0 : k=0
    · subst k
      simpa using (Sum.inl.inj hk).symm
    · simp [hk0] at hk
  · intro hi
    subst i
    exact ⟨0,by simp,ht.1,by
      simpa only [Function.update_self,zero_add,hpause] using htρ⟩

end
end MindFormal.Logic.L82.NG1
