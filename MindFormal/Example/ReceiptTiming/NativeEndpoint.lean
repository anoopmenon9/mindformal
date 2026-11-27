import MindFormal.Example.ReceiptTiming.JointCase

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable {F : ReceiptFamily} {arm : Arm} {G : EquationGround Ω Source}
  {hG : CompletedEquationGround G} {ω : Ω}

theorem NativeArmTube.endpoint_event (T : NativeArmTube F arm G hG ω) :
    ((F.D arm G hG ω).coupledHistory false).val.val (F.A.P.index+1)=
      (F.A.P.S+10,Sum.inl a) := by
  let E := F.E arm G hG
  let D := E.supportHistory ω
  let S := D.native F.A.P.H false
  have hS : (S.search F.A.P.index).event=some (F.A.P.S,a) :=
    (E.support_record_event_iff ⟨F.A.P.H,F.A.P.horizon_positive.le⟩ false
      F.A.P.index ω F.A.P.S a).mp T.opens_main
  have hr : S.release (F.A.P.index+1)=F.A.P.S+10 := S.next_release _ _ _ hS
  obtain ⟨hb,hq⟩ := endpoint_winner arm (F.reference arm).v
    (by cases arm <;> exact (F.reference _).endpoint)
    (T.main 10 (by norm_num))
  have hw := a_read_winner F.ε (D.realPath (F.A.P.S+10)) hb hq
  have hreads : D.reads=(mind F.ε).reads := rfl
  have he := qualified_release_priority (S.search (F.A.P.index+1))
    (by rw [hr]; unfold Preparation.H; linarith) a
    (by simpa only [hreads,hr] using hw.1)
    (by simpa only [hreads,hr] using hw.2.1)
    (by simpa only [hreads,hr] using hw.2.2)
  have he' : (S.search (F.A.P.index+1)).event=some (F.A.P.S+10,a) :=
    by simpa only [hr] using he
  exact (E.support_record_event_iff ⟨F.A.P.H,F.A.P.horizon_positive.le⟩ false
    (F.A.P.index+1) ω (F.A.P.S+10) a).mpr he'

theorem NativeArmTube.no_intermediate_output (T : NativeArmTube F arm G hG ω)
    {k : ℕ} {t : ℝ} {i : Content}
    (he : ((((F.E arm G hG).supportHistory ω).native F.A.P.H false).search k).event=some (t,i)) :
    t ≤ F.A.P.S ∨ F.A.P.S+10 ≤ t := by
  let E := F.E arm G hG
  let S := (E.supportHistory ω).native F.A.P.H false
  have hS : (S.search F.A.P.index).event=some (F.A.P.S,a) :=
    (E.support_record_event_iff ⟨F.A.P.H,F.A.P.horizon_positive.le⟩ false
      F.A.P.index ω F.A.P.S a).mp T.opens_main
  rcases lt_trichotomy k F.A.P.index with hk | hk | hk
  · have hs := native_event_separated S hk he hS
    exact Or.inl (by change t+10 ≤ F.A.P.S at hs; linarith)
  · rw [hk,hS] at he
    have ht := congrArg Prod.fst (Option.some.inj he)
    exact Or.inl (le_of_eq ht.symm)
  · exact Or.inr (native_event_separated S hk hS he)

/-- The endpoint record enters the strict past only after the act. Its
nonzero, label-specific packet is covered by S+11 and the same event bill. -/
theorem NativeArmTube.endpoint_packet (T : NativeArmTube F arm G hG ω)
    {t : ℝ} (ht : F.A.P.S+10 < t) (ht' : t < F.A.P.S+10+1/2) :
    t < F.A.P.H ∧
      endpointReturn F.A.P a (inputPast ((F.D arm G hG ω).coupledHistory false).val t) ∧
      receivedInput F.A.P arm F.ε F.γ
        (inputPast ((F.D arm G hG ω).coupledHistory false).val t) a=F.ε^2 ∧
      0 < F.ε^2 := by
  let h := ((F.D arm G hG ω).coupledHistory false).val
  have ht0 : 0 ≤ t := by linarith [F.A.P.S_positive]
  have hu := past_window_label ht0 ht T.endpoint_event
  have hp : endpointReturn F.A.P a (inputPast h t) := by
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
  have hn : ¬recentLabel F.A.P.S a (inputPast h t) := by
    rintro ⟨k,hk0,hkS,hki,hkt,htk⟩
    simp only [inputPast,max_eq_left ht0] at hkS htk
    linarith
  refine ⟨by unfold Preparation.H; linarith,hp,?_,sq_pos_of_pos F.ε_pos⟩
  change receivedInput F.A.P arm F.ε F.γ (inputPast h t) a=F.ε^2
  simp only [receivedInput,show a≠2 from by decide,show a≠3 from by decide,ite_false,
    receiptCue,ite_eq_right hd,ite_eq_right hm,preparationPacket,
    ite_eq_right hn,ite_eq_left hp,zero_add]

theorem NativeArmTube.approval_bound (T : NativeArmTube F arm G hG ω) :
    |approval (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10))-
      (referenceSteady+(match arm with
        | .lateGood => referenceShift | .lateBad => -referenceShift | .steady => 0))| ≤ 4/1000 := by
  have hc := T.main 10 (by norm_num)
  have he := approval_error (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10))
    (heldState (F.reference arm).v 10)
  rw [held_approval] at he
  have hr := (F.reference arm).endpoint
  cases arm <;> dsimp only at hr ⊢ <;> rw [hr] at he <;> linarith

end
end MindFormal.ReceiptTiming
