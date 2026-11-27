import MindFormal.Example.A617Market.Acquired.Numbers

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable {F : ReceiptFamily} {arm : Arm} {G : EquationGround Ω Source}
  {hG : CompletedEquationGround G} {ω : Ω}

theorem NativeArmTube.approval_bound (T : NativeArmTube F arm G hG ω) :
    |approval (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10))-
      acquiredReferenceApproval| ≤ 4/1000 := by
  have hc := T.main 10 (by norm_num)
  have he := approval_error (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10))
    (ReceiptTiming.heldState (F.reference arm).v 10)
  rw [held_approval,(F.reference arm).endpoint] at he
  linarith

theorem NativeArmTube.cyclic_gain (T : NativeArmTube F arm G hG ω) :
    (53/100:ℝ) < -approval (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10)) ∧
      (13/100:ℝ) <
        nativeO (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10)) b-
        nativeO (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10)) a := by
  have hb := abs_le.mp T.approval_bound
  have hr := acquired_reference_bounds
  have hc := T.main 10 (by norm_num)
  have ha := abs_le.mp (nativeO_error (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10))
    (ReceiptTiming.heldState (F.reference arm).v 10) a)
  have hbb := abs_le.mp (nativeO_error (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10))
    (ReceiptTiming.heldState (F.reference arm).v 10) b)
  have hd := held_O_difference (F.reference arm).v 10
  rw [held_approval,(F.reference arm).endpoint] at hd
  constructor <;> linarith

theorem b_read_winner (ε : ℝ) (s : PhysicalState 4 2 Unit Unit)
    (hab : nativeO s.val a < nativeO s.val b) (hqb : 0 ≤ nativeO s.val b+1) :
    0 ≤ (mind ε).reads.guards false s b ∧
    (∀ j,0 ≤ (mind ε).reads.guards false s j →
      (mind ε).reads.scores false s j ≤ (mind ε).reads.scores false s b) ∧
    (∀ j,0 ≤ (mind ε).reads.guards false s j →
      (mind ε).reads.scores false s j=(mind ε).reads.scores false s b → b ≤ j) := by
  have hg (j : Content) : (mind ε).reads.guards false s j=
      if j<2 then nativeO s.val j+1 else -1 := action_guard ε s j
  have hv (j : Content) : (mind ε).reads.scores false s j=nativeO s.val j := action_score ε s j
  refine ⟨by rw [hg]; simpa only [b,show (0:Content)<2 from by decide,ite_true] using hqb,?_,?_⟩
  · intro j hj
    fin_cases j
    · exact le_rfl
    · rw [hv,hv]; exact hab.le
    · norm_num [hg] at hj
    · norm_num [hg] at hj
  · intro j _ _
    exact Fin.zero_le j

theorem NativeArmTube.endpoint_event (T : NativeArmTube F arm G hG ω) :
    ((F.D arm G hG ω).coupledHistory false).val.val (F.A.P.index+1)=
      (F.A.P.S+10,Sum.inl b) := by
  let E := F.E arm G hG
  let D := E.supportHistory ω
  let S := D.native F.A.P.H false
  have hS : (S.search F.A.P.index).event=some (F.A.P.S,a) :=
    (E.support_record_event_iff ⟨F.A.P.H,F.A.P.horizon_positive.le⟩ false
      F.A.P.index ω F.A.P.S a).mp T.opens_main
  have hr : S.release (F.A.P.index+1)=F.A.P.S+10 := S.next_release _ _ _ hS
  have hab : nativeO (D.state (F.A.P.S+10)) a < nativeO (D.state (F.A.P.S+10)) b := by
    have := T.cyclic_gain.2
    change (13/100:ℝ) < nativeO (D.state (F.A.P.S+10)) b-nativeO (D.state (F.A.P.S+10)) a at this
    linarith
  have hqb : 0 ≤ nativeO (D.state (F.A.P.S+10)) b+1 := by
    have hc := T.main 10 (by norm_num)
    have hb := abs_le.mp (nativeO_error (D.state (F.A.P.S+10))
      (ReceiptTiming.heldState (F.reference arm).v 10) b)
    have href : nativeO (ReceiptTiming.heldState (F.reference arm).v 10) b=1 := by
      norm_num [nativeO,ReceiptTiming.heldState,referenceState,mindActivity,mindValue,a,b]
    rw [href] at hb
    change ‖D.state (F.A.P.S+10)-ReceiptTiming.heldState (F.reference arm).v 10‖ < 1/1000 at hc
    linarith
  have hw := b_read_winner F.ε (D.realPath (F.A.P.S+10)) hab hqb
  have hreads : D.reads=(mind F.ε).reads := rfl
  have he := qualified_release_priority (S.search (F.A.P.index+1))
    (by rw [hr]; unfold Preparation.H; linarith) b
    (by simpa only [hreads,hr] using hw.1)
    (by simpa only [hreads,hr] using hw.2.1)
    (by simpa only [hreads,hr] using hw.2.2)
  have he' : (S.search (F.A.P.index+1)).event=some (F.A.P.S+10,b) :=
    by simpa only [hr] using he
  exact (E.support_record_event_iff ⟨F.A.P.H,F.A.P.horizon_positive.le⟩ false
    (F.A.P.index+1) ω (F.A.P.S+10) b).mpr he'

/-- The native reassignment changes both the received cue and the primary
reward after the release; strict-past access prevents anticipation. -/
theorem NativeArmTube.endpoint_received (T : NativeArmTube F arm G hG ω)
    {t : ℝ} (ht : F.A.P.S+10 < t) (ht' : t < F.A.P.S+10+1/2) :
    t < F.A.P.H ∧
      receivedInput F.A.P arm F.ε F.γ
        (inputPast ((F.D arm G hG ω).coupledHistory false).val t) b=1+F.ε^2 ∧
      receivedInput F.A.P arm F.ε F.γ
        (inputPast ((F.D arm G hG ω).coupledHistory false).val t) 2=F.ε/4 := by
  let h := ((F.D arm G hG ω).coupledHistory false).val
  have ht0 : 0 ≤ t := by linarith [F.A.P.S_positive]
  have hu := past_window_label ht0 ht T.endpoint_event
  have hp : endpointReturn F.A.P b (inputPast h t) := by
    exact ⟨by simpa only [inputPast,max_eq_left ht0] using ht,
      by simpa only [inputPast,max_eq_left ht0] using ht',hu⟩
  have hd : ¬demonstration F.A.P (inputPast h t) := by
    intro hh
    simp only [inputPast,max_eq_left ht0] at hh
    linarith [hh.2.1]
  have hm : ¬mainWindow F.A.P (inputPast h t) := by
    intro hh
    simp only [mainWindow,inputPast,max_eq_left ht0] at hh
    linarith [hh.2]
  have hn : ¬recentLabel F.A.P.S b (inputPast h t) := by
    rintro ⟨k,hk0,hkS,hki,hkt,htk⟩
    simp only [inputPast,max_eq_left ht0] at hkS htk
    linarith
  refine ⟨by unfold Preparation.H; linarith,?_,?_⟩
  · change receivedInput F.A.P arm F.ε F.γ (inputPast h t) b=1+F.ε^2
    simp only [receivedInput,show b≠2 from by decide,show b≠3 from by decide,ite_false,
      receiptCue,ite_eq_right hd,ite_eq_right hm,ite_eq_left hp,ite_true,
      preparationPacket,ite_eq_right hn,add_zero]
  · change receivedInput F.A.P arm F.ε F.γ (inputPast h t) 2=F.ε/4
    simp only [receivedInput,ite_true,receiptReward,ite_eq_right hd,
      hm,false_and,ite_false,ite_eq_left hp]
    ring

end
end MindFormal.A617Market.Acquired
