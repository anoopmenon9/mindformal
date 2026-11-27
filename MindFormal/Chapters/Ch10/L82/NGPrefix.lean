import MindFormal.Chapters.Ch10.L82.NGReference

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Exact returned input on the constructed first native refractory
interval. The open start of a return and its expiration are distinct from
the closed start and half-open end of the native focus pulse. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem short_history (ε : ℝ) (hε : 0 < ε)
    (P : PhysicalGlobalData 6 2 Unit Unit)
    (hstart : P.start=start) (hreads : P.reads=(mind ε hε).reads)
    (hpause : P.pause=fun _ ↦ (1/5:ℝ))
    (R : ℝ≥0) (hR : (R:ℝ)<1/5) (c : Bool) :
    ((P.toFinite R).coupledHistory c).val=singleCheck := by
  rw [(physical_coupled_solution (P.toFinite R)).2 c]
  apply Subtype.ext
  funext k
  cases k with
  | zero =>
    have he := (physicalGlobal_native_event P R c 0).symm.trans
      (initial_native_check ε hε P hstart hreads R c)
    simp only [PhysicalGlobalData.finiteEvent] at he
    simp only [nativeActionHistory,he]
    simp [singleCheck,recordAction]
  | succ k =>
    have he := (physicalGlobal_native_event P R c (k+1)).symm.trans
      (short_native_none ε hε P hstart hreads hpause R hR c k)
    simp only [PhysicalGlobalData.finiteEvent] at he
    simp only [nativeActionHistory,he]
    simp [singleCheck,recordAction,emptyHistory]

theorem single_time (k : ℕ) : (singleCheck.val k).1=0 := by
  by_cases hk : k=0
  · subst k
    simp [singleCheck,recordAction]
  · simp [singleCheck,recordAction,Function.update_of_ne hk,emptyHistory,emptyActionSlot]

theorem single_past_positive {t : ℝ} (ht : 0 < t) :
    actionPast t singleCheck=singleCheck := by
  apply Subtype.ext
  funext k
  simp only [actionPast,single_time,ht,ite_true]

theorem single_past_zero : actionPast 0 singleCheck=emptyHistory Content := by
  apply Subtype.ext
  funext k
  simp [actionPast,single_time,emptyHistory]

theorem single_next : RetainedClock.nextIndex singleCheck=1 := by
  let : DecidableEq Content := fun a b ↦ Classical.propDecidable (a=b)
  unfold RetainedClock.nextIndex
  apply (Nat.find_eq_iff _).mpr
  constructor
  · simp [singleCheck,recordAction,emptyHistory,emptyActionSlot]
  · intro k hk
    have hk0 : k=0 := by omega
    subst k
    simp [singleCheck,recordAction]

theorem empty_next : RetainedClock.nextIndex (emptyHistory Content)=0 := by
  let : DecidableEq Content := fun a b ↦ Classical.propDecidable (a=b)
  unfold RetainedClock.nextIndex
  apply (Nat.find_eq_iff _).mpr
  simp [emptyHistory,emptyActionSlot]

theorem single_mark {duration t : ℝ} (ht : 0 < t) (hd : t < duration) :
    TaskPreparations.pulseMark duration t (actionPast t singleCheck)=Sum.inl checkPort := by
  rw [single_past_positive ht]
  unfold TaskPreparations.pulseMark TaskPreparations.lastSlot
  rw [single_next]
  simp [singleCheck,recordAction,ht,hd]

theorem zero_mark (duration : ℝ) :
    TaskPreparations.pulseMark duration 0 (actionPast 0 singleCheck)=Sum.inr () := by
  rw [single_past_zero]
  simp [TaskPreparations.pulseMark,empty_next]

theorem expired_mark {duration t : ℝ} (ht : 0 < t) (hd : duration ≤ t) :
    TaskPreparations.pulseMark duration t (actionPast t singleCheck)=Sum.inr () := by
  rw [single_past_positive ht]
  unfold TaskPreparations.pulseMark TaskPreparations.lastSlot
  rw [single_next]
  simp [singleCheck,recordAction,not_lt.mpr hd]

theorem single_focus {t : ℝ} (ht : 0 ≤ t) (hρ : t < 1/5) (i : Content) :
    historyPulse (1/5) singleCheck t i=if i=checkPort then 1 else 0 := by
  unfold historyPulse
  congr 1
  apply propext
  constructor
  · rintro ⟨k,hk,_,_⟩
    by_cases hk0 : k=0
    · subst k
      simpa [singleCheck,recordAction] using (Sum.inl.inj hk).symm
    · simp [singleCheck,recordAction,Function.update_of_ne hk0,
        emptyHistory,emptyActionSlot] at hk
  · intro hi
    subst i
    exact ⟨0,by simp [singleCheck,recordAction],by simpa [single_time] using ht,
      by simpa [single_time] using hρ⟩

theorem short_focus (ε : ℝ) (hε : 0 < ε)
    (P : PhysicalGlobalData 6 2 Unit Unit)
    (hstart : P.start=start) (hreads : P.reads=(mind ε hε).reads)
    (hpause : P.pause=fun _ ↦ (1/5:ℝ))
    (R : ℝ≥0) (hR : (R:ℝ)<1/5)
    (t : ℝ) (ht : t ∈ Icc 0 (R:ℝ)) (i : Content) :
    P.pulse t i=if i=checkPort then 1 else 0 := by
  rw [physicalGlobal_pulse_eq P R t ht,
    short_history ε hε P hstart hreads hpause R hR,hpause]
  exact single_focus ht.1 (ht.2.trans_lt hR) i

theorem reference_short_input (ε : ℝ) (hε : 0 < ε)
    (R : ℝ≥0) (hR : (R:ℝ)<1/5) (teachingEnd checkingEnd duration : ℝ)
    (t : ℝ) (ht : t ∈ Icc 0 (R:ℝ)) :
    (coupledReference ε hε teachingEnd checkingEnd duration).input t=
      input ε teachingEnd checkingEnd duration t (actionPast t singleCheck) := by
  rw [physicalGlobal_input_eq _ R t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1,short_history ε hε _ rfl rfl rfl R hR]
  rfl

theorem omission_thought_zero (ε duration t : ℝ) (ht : t ∈ Ico 0 (1:ℝ))
    (h : FiniteActionHistory Content) :
    input ε 0 1 duration t h thought=0 := by
  have hs : stage 0 1 t=1 := by simp [stage,not_lt.mpr ht.1,ht.2]
  have hr (mark : Content ⊕ Unit) : returnInput ε mark thought=0 := by
    cases mark <;> simp [returnInput,thought,negativeWord,donePort,token,checkPort]
  simp only [input,hs,hr,add_zero]
  norm_num [presentation,thought,checkPort,negativeWord]

theorem reference_no_thought_input (ε : ℝ) (hε : 0 < ε)
    (duration : ℝ) (t : ℝ) (ht : t ∈ Ico 0 (1/5:ℝ)) :
    (coupledReference ε hε 0 1 duration).input t thought=0 := by
  rw [reference_short_input ε hε ⟨t,ht.1⟩ ht.2 0 1 duration t ⟨ht.1,le_rfl⟩]
  exact omission_thought_zero ε duration t ⟨ht.1,by linarith [ht.2]⟩ _

theorem reference_no_thought_focus (ε : ℝ) (hε : 0 < ε)
    (duration : ℝ) (t : ℝ) (ht : t ∈ Ico 0 (1/5:ℝ)) :
    (coupledReference ε hε 0 1 duration).pulse t thought=0 := by
  rw [short_focus ε hε _ rfl rfl rfl ⟨t,ht.1⟩ ht.2 t ⟨ht.1,le_rfl⟩]
  norm_num [thought,checkPort]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem own_return_during (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H R : ℝ≥0) (hR : (R:ℝ)<1/5)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω)
    (hω : let E := experiment ε hε G hG H teachingEnd checkingEnd duration
      E.own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Ioc 0 (R:ℝ)) (hd : t < duration) (i : Content) :
    let E := experiment ε hε G hG H teachingEnd checkingEnd duration
    (E.supportHistory ω).input t i=
      presentation (stage teachingEnd checkingEnd t) i+returnInput ε (.inl checkPort) i := by
  dsimp only
  rw [own_input ε hε G hG H R teachingEnd checkingEnd duration ω hω t ⟨ht.1.le,ht.2⟩,
    own_short_history ε hε G hG H R hR]
  simp only [input,single_mark ht.1 hd]

/-- The actual first act changes two primary inputs. The returned pulse
is strictly positive even though the tested omission link starts at zero. -/
theorem own_positive_return (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H R : ℝ≥0) (hR : (R:ℝ)<1/5)
    (teachingEnd checkingEnd duration : ℝ) (ω : Ω)
    (hω : let E := experiment ε hε G hG H teachingEnd checkingEnd duration
      E.own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Ioc 0 (R:ℝ)) (hd : t < duration) :
    let P := (experiment ε hε G hG H teachingEnd checkingEnd duration).supportHistory ω
    P.input t negativeWord=
      presentation (stage teachingEnd checkingEnd t) negativeWord+ε ∧
    P.input t donePort=presentation (stage teachingEnd checkingEnd t) donePort+ε := by
  dsimp only
  constructor <;>
    rw [own_return_during ε hε G hG H R hR teachingEnd checkingEnd duration ω hω t ht hd]
  · rw [(check_return ε).1]
  · rw [(check_return ε).2]

end
end MindFormal.Logic.L82.NG1
