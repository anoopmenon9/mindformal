import MindFormal.Example.A695LogicPaper.TC7NativeFields
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory MindFormal.OmissionTests
open scoped NNReal

variable {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam) (ε : ℝ) (hε : 0<ε) (noise : ℝ)

theorem small_output_guard (y : PhysicalState 6 1 Unit Unit) (i : Fin 6) :
    (smallInstance hν hlam ε hε noise).reads.guards false y i=
      if i.val<2 then mindActivity y.val i-(3/20 : ℝ) else -1 := by
  simp [PhysicalNativeReads.guards,smallInstance,smallData,omissionData,
    RationalMind.toInstance,RationalMind.readMap,linearRead_apply,physicalReadState]

/-- Initial release and all six output masks are included in the
certificate. The first native record follows from the actual activity
history, including the quiet examination and transition prefix. -/
theorem first_record_of_activity {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω 6 1 Unit Unit Unit)
    (hmind : E.mind=smallInstance hν hlam ε hε noise)
    (ω : Ω) (H : ℝ≥0) {p : ℝ}
    (winner : Fin 6) (hw : winner.val<2)
    (hbefore : ∀ t∈Ico (0 : ℝ) p,∀ j : Fin 6,j.val<2 →
      (E.supportHistory ω).x t j<3/20)
    (hloser : ∀ t∈Icc p (H : ℝ),∀ j : Fin 6,j≠winner → j.val<2 →
      (E.supportHistory ω).x t j<3/20)
    (hwin : 3/20 ≤ (E.supportHistory ω).x H winner) :
    (E.supportRecord H false 0 ω).2=Sum.inl winner := by
  let G := E.supportHistory ω
  have hreads : G.reads=(smallInstance hν hlam ε hε noise).reads := by
    change E.mind.reads=(smallInstance hν hlam ε hε noise).reads
    rw [hmind]
  have hguard (t : ℝ) (j : Fin 6) :
      G.reads.guards false (G.realPath t) j=
        if j.val<2 then G.x t j-(3/20 : ℝ) else -1 := by
    rw [hreads,small_output_guard]
    rfl
  have hr : ((G.native H false).release 0 : ℝ)=0 := (G.native H false).initial_release
  obtain ⟨t,_,he⟩ := native_first_certificate ((G.native H false).search 0) winner
    (L:=p) (U:=H) (by rw [hr]; exact H.coe_nonneg) le_rfl
    (by
      intro t hrt htp j
      have ht0 : 0 ≤ t := by rwa [hr] at hrt
      rw [hguard]
      by_cases hj : j.val<2
      · simp only [hj,ite_true]
        exact sub_neg.mpr (hbefore t ⟨ht0,htp⟩ j hj)
      · simp only [hj,ite_false]
        norm_num)
    (by rw [hguard,ite_eq_left hw]; exact sub_nonneg.mpr hwin)
    (by
      intro t ht j hj hqual
      rw [hguard] at hqual
      by_cases hj2 : j.val<2
      · simp only [hj2,ite_true] at hqual
        exact False.elim ((not_le.mpr (hloser t ht j hj hj2)) (by linarith))
      · simp only [hj2,ite_false] at hqual
        norm_num at hqual)
  have hrecord := (E.support_record_event_iff H false 0 ω t winner).mpr he
  exact congrArg Prod.snd hrecord

end
end MindFormal.A695LogicPaper.TC7
