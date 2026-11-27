import MindFormal.Chapters.Ch16.A695LogicPaper.PaperPaymentWorld

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper Logic.L82.Paper
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Γ : Type*} [Fintype Γ]

def paymentBaseline : ℝ := ∑ i∈gameComputational (viewCount Γ),
  ((i.val : ℝ)/((viewCount Γ+4 : ℕ)+1 : ℝ))*paperBackground Γ

/-- The physical reward and cost pulses contribute their declared amounts;
the unequal background deliveries remain a separately charged real cost. -/
theorem post_payment_difference (Λ reward cost : ℝ) :
    gameDelivery (viewCount Γ) (postPayment (Γ:=Γ) (paperBackground Γ) Λ reward cost) 0-
      gameDelivery (viewCount Γ) (postPayment (Γ:=Γ) (paperBackground Γ) Λ reward cost) 1=
        Λ*(reward-cost)-paymentBaseline (Γ:=Γ) := by
  have hn : (0 : Fin (viewCount Γ+4))≠3:=by
    intro h;have hh:=congrArg Fin.val h
    norm_num [Nat.mod_eq_of_lt (by omega : 3<viewCount Γ+4)] at hh
  have hv (i : Fin (viewCount Γ+4)) (hi : i∈gameComputational (viewCount Γ)) :
      postPayment (Γ:=Γ) (paperBackground Γ) Λ reward cost i=paperBackground Γ := by
    have hm:=(Finset.mem_filter.mp hi).2
    simp only [postPayment,ite_eq_right hm.1,ite_eq_right hm.2,add_zero]
  have hsum := Finset.sum_congr rfl hv
  have hw := Finset.sum_congr rfl (fun i hi ↦ congrArg
    (fun x ↦ deliveryWeight i*x) (hv i hi))
  change (∑ i∈gameComputational (viewCount Γ),
      postPayment (Γ:=Γ) (paperBackground Γ) Λ reward cost i)+
      postPayment (Γ:=Γ) (paperBackground Γ) Λ reward cost 0-
    ((∑ i∈gameComputational (viewCount Γ),deliveryWeight i*
      postPayment (Γ:=Γ) (paperBackground Γ) Λ reward cost i)+
      postPayment (Γ:=Γ) (paperBackground Γ) Λ reward cost 3)=_
  rw [hsum,hw]
  simp only [postPayment,ite_true,ite_eq_right hn,ite_eq_right hn.symm,add_zero,
    deliveryWeight,add_mul,one_mul,Finset.sum_add_distrib,paymentBaseline]
  ring

theorem payment_baseline_nonnegative : 0 ≤ paymentBaseline (Γ:=Γ) :=
  Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (by positivity) paper_background_bounds.1)

end
end MindFormal.A695LogicPaper.PaperGames
