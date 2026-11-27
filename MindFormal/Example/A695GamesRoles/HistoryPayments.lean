import MindFormal.Example.A695GamesRoles.ReceiptHistory

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory RetainedCalendar
open scoped BigOperators

theorem receipt_integrable (epsilon : ℝ) (h : RawHist) (c : Fin 3) (s t : ℝ) :
    IntervalIntegrable (fun u ↦ receipts epsilon u h c) volume s t := by
  have hm : Measurable (fun u ↦ receipts epsilon u h c) :=
    (receipts_measurable epsilon c).comp (measurable_id.prodMk measurable_const)
  have hi : IntegrableOn (fun u ↦ receipts epsilon u h c) (uIcc s t) :=
    IntegrableOn.of_bound (by exact measure_Icc_lt_top) hm.aestronglyMeasurable.restrict 28
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (receipts_bounds epsilon u h c).1]
        exact (receipts_bounds epsilon u h c).2)
  exact intervalIntegrable_iff.mpr (hi.mono_set uIoc_subset_uIcc)

theorem history_payments {epsilon : ℝ} (arm : Bool) (h : RawHist) {f0 : ℝ}
    (hF : ∀ j<4,(h 0).val j=(f0+freeTime epsilon j,Sum.inl (policyLabel arm)))
    (hP : ∀ k : Fin 10,∃ t∈Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2),
      (h 1).val k.val=(t,Sum.inl (phaseWinner arm k))) :
    ((∑ j : Fin 4,freePay h j.val 0)-(∑ j : Fin 4,freePay h j.val 1)=
      if arm then 10 else 4) ∧
    ((∑ j : Fin 3,pairPay h j.val 0)-(∑ j : Fin 3,pairPay h j.val 1)=3) := by
  have hp : ∀ k : Fin 10,((h 1).val k.val).2=Sum.inl (phaseWinner arm k) := by
    intro k
    obtain ⟨t,_,hm⟩ := hP k
    rw [hm]
  have hf : ∀ j : Fin 4,((h 0).val j.val).2=Sum.inl (policyLabel arm) := by
    intro j
    rw [hF j.val j.isLt]
  have hfree (j : Fin 4) (c : Fin 3) : freePay h j.val c=
      table (.inl (policyLabel arm)) (.inl (phaseWinner arm ⟨3*j.val,by omega⟩)) c := by
    unfold freePay
    rw [hf j,hp ⟨3*j.val,by omega⟩]
  have hpair (j : Fin 3) (c : Fin 3) : pairPay h j.val c=
      (table (.inl (policyLabel arm)) (.inl 0) c+
        table (.inl (policyLabel arm)) (.inl 1) c)/2 := by
    have hf' := hf ⟨j.val,by omega⟩
    have hy := hp ⟨3*j.val+1,by omega⟩
    have hr := hp ⟨3*j.val+2,by omega⟩
    have hyw : phaseWinner arm (⟨3*j.val+1,by omega⟩:Fin 10)=0 := by
      simp [phaseWinner,show (3*j.val+1)%3=1 by omega]
    have hrw : phaseWinner arm (⟨3*j.val+2,by omega⟩:Fin 10)=1 := by
      simp [phaseWinner,show (3*j.val+2)%3=2 by omega]
    rw [hyw] at hy
    rw [hrw] at hr
    simp only [pairPay,hf',hy,hr]
  simp only [hfree,hpair]
  cases arm <;> norm_num [phaseWinner,policyLabel,table,label,Feedback.payoff,Fin.sum_univ_succ]

end
end MindFormal.A695GamesRoles.Learner
