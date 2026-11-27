import MindFormal.Chapters.Ch16.A695LogicPaper.PaperCostUntil
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperReceiptPulse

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

/-- Processing is charged through the payment time, including waiting for
all other participants. Erroneous views still obey the two-content cap. -/
theorem receipt_processing_rate (hκ : P.parameters.κ=gameDelivery (viewCount Γ))
    (ω : Ω) (hg : (E).own.data.toPhysicalNoiseData.Good ω) (t : ℝ)
    (ht : t∈Icc (0 : ℝ) Q.paymentTime) :
    0 ≤ P.parameters.κ (((E).supportHistory ω).input t) 1-
      P.parameters.κ (((E).supportHistory ω).input t) 0 ∧
    P.parameters.κ (((E).supportHistory ω).input t) 1-
      P.parameters.κ (((E).supportHistory ω).input t) 0 ≤ 9/4 := by
  have hr (h : FiniteActionHistory (Fin (viewCount Γ+4))) :
      ((E).supportHistory ω).read t h=observation (drawPattern draw) (paperBackground Γ)
        (historyState initial (drawDecode bit start table) h) := by
    change (if _ then _ else _)=_
    rw [ite_eq_left hg]
    change receiptInput initial (drawDecode bit start table) draw Q.deadline Q.paymentTime
      Q.scale (Q.reward (Q.record ω)) (Q.cost (Q.record ω)) t h=_
    rw [receiptInput,ite_eq_left ht.2]
    rfl
  rw [hκ,input_native_history _ Q.paymentTime t ht,hr,draw_observation_code]
  exact game_code_rate _ _

/-- The full real primary bill is integrable and bounded on the original
noise. This includes the prepared display and all failed or late branches. -/
theorem receipt_processing_bill (hκ : P.parameters.κ=gameDelivery (viewCount Γ)) :
    Integrable (actualGameLossUntil P (E) Q.paymentTime) ground.μ ∧
    ∀ᵐ ω ∂ground.μ,0 ≤ actualGameLossUntil P (E) Q.paymentTime ω ∧
      actualGameLossUntil P (E) Q.paymentTime ω ≤ 9*(Q.paymentTime : ℝ)/4 := by
  have hr:=receipt_processing_rate P σs hs ground complete v initial draw bit start table Q hκ
  refine ⟨game_program_cost_until_integrable P (E) Q.paymentTime hr,?_⟩
  filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hg
  exact (game_program_cost_until P (E) Q.paymentTime hr ω hg).2

end
end MindFormal.A695LogicPaper.PaperGames
