import MindFormal.Chapters.Ch16.A695LogicPaper.PaperReceiptExperiment
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperPaidExecution
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperPaymentRates

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Γ Ω Y : Type*} [Fintype Γ] [MeasurableSpace Ω]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)
  (Q : Receipt Γ Ω Y ground.filtration)
local notation "E" => receiptExperiment P σs hs ground complete v initial draw bit start table Q
local notation "decode" => drawDecode bit start table

theorem receipt_actual_pulse (ω : Ω) (hg : (E).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t∈Ioc (Q.paymentTime : ℝ) (Q.paymentTime+1)) :
    ((E).supportHistory ω).input t=postPayment (paperBackground Γ) Q.scale
      (Q.reward (Q.record ω) (committedPaper (E) initial decode ω))
      (Q.cost (Q.record ω) (committedPaper (E) initial decode ω)) := by
  let G:=(E).supportHistory ω
  have hHK : Q.deadline ≤ Q.paymentTime+1:=
    Q.payment_after_commitment.trans (by simp)
  have hd : (Q.deadline : ℝ) ≤ Q.paymentTime:=by
    exact_mod_cast Q.payment_after_commitment
  have hH : (Q.deadline : ℝ) ≤ t:=hd.trans ht.1.le
  have hp:=committed_history_compatible G Q.deadline (Q.paymentTime+1) hHK
    Q.deadline le_rfl false
  simp only [NNReal.coe_add,NNReal.coe_one] at hp
  rw [input_native_history G (Q.paymentTime+1) t ⟨Q.paymentTime.coe_nonneg.trans ht.1.le,
    by exact_mod_cast ht.2⟩]
  change (if _ then _ else _)=_
  rw [ite_eq_left hg]
  change receiptInput initial decode draw Q.deadline Q.paymentTime Q.scale
    (Q.reward (Q.record ω)) (Q.cost (Q.record ω)) t
    (actionPast t (nativeActionHistory (G.native (Q.paymentTime+1) false)))=_
  rw [receiptInput,ite_eq_right (not_le_of_gt ht.1),ite_eq_left ht.2,
    actionPast_comp,min_eq_left hH,← hp]
  rfl

/-- Reward and cost are actual signed primary deliveries during the unit
pulse. The nonzero background bill is explicitly retained. The same global
physical run continues after the participant's scoring commitment. -/
theorem receipt_physical_payment (hκ : P.parameters.κ=gameDelivery (viewCount Γ))
    (ω : Ω) (hg : (E).own.data.toPhysicalNoiseData.Good ω) :
    (∫ t in Ioc (Q.paymentTime : ℝ) (Q.paymentTime+1),
      P.parameters.κ (((E).supportHistory ω).input t) 0-
        P.parameters.κ (((E).supportHistory ω).input t) 1)=
      Q.scale*(Q.reward (Q.record ω) (committedPaper (E) initial decode ω)-
        Q.cost (Q.record ω) (committedPaper (E) initial decode ω))-
          paymentBaseline (Γ:=Γ) := by
  have he : (fun t ↦ P.parameters.κ (((E).supportHistory ω).input t) 0-
      P.parameters.κ (((E).supportHistory ω).input t) 1)=ᵐ[
        volume.restrict (Ioc (Q.paymentTime : ℝ) (Q.paymentTime+1))]
      fun _ ↦ Q.scale*(Q.reward (Q.record ω) (committedPaper (E) initial decode ω)-
        Q.cost (Q.record ω) (committedPaper (E) initial decode ω))-paymentBaseline (Γ:=Γ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [receipt_actual_pulse P σs hs ground complete v initial draw bit start table Q ω hg t ht,hκ]
    exact post_payment_difference _ _ _
  rw [integral_congr_ae he,integral_const,measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le (by linarith)]
  simp only [add_sub_cancel_left,one_smul]

end
end MindFormal.A695LogicPaper.PaperGames
