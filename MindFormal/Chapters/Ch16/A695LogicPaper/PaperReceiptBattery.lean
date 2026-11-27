import MindFormal.Chapters.Ch16.A695LogicPaper.PaperPaidExecution
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperReceiptExperiment
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperGameBattery

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
local instance paperReceiptBatteryLocal1 : DecidableEq Symbol := Classical.decEq Symbol

/-- One positive-noise admitted member is chosen before all algorithms,
participants, scoring rules, scales and deadlines in the finite battery.
The error refers to literal records on those same paid physical runs. -/
theorem finite_receipt_execution {I Ω Y : Type*} [Finite I] [MeasurableSpace Ω]
    [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
    (complete : CompletedEquationGround ground) (F : I → Execution)
    (v : I → Fin (viewCount Symbol+4) → PageFamily.Values) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs),
      InstanceAdmission (drawMind P σs) ∧ P.parameters.κ=gameDelivery (viewCount Symbol) ∧
      0 < P.parameters.σ ∧ 0 < σs ∧
      ∀ Q : I → Receipt Symbol Ω Y ground.filtration,
        (∀ i,((F i).count : ℝ) < (Q i).deadline ∧
          ((Q i).deadline : ℝ) ≤ (F i).count+1) →
        let E:=fun i ↦ receiptExperiment P σs hs ground complete (v i) (F i).initial
          drawView bitGlyph (.write 1 ((F i).initial.view 1)) RandomInput.table (Q i)
        (∀ i,MeasurableSet {ω | committedAgreement (E i) (F i) ω}) ∧
        ∀ B : Set Ω,MeasurableSet[ground.filtration 0] B →
          ground.μ.real (B ∩ ⋃ i,{ω | ¬committedAgreement (E i) (F i) ω}) ≤
            ε*ground.μ.real B := by
  let : Fintype I:=Fintype.ofFinite I
  let := ground.probability
  let budget:=∑ i,(F i).count
  obtain ⟨P,σs,hs,had,hκ,hσ,hσs,hprice,_⟩:=game_native_battery ground complete
    drawView bitGlyph (.move false) RandomInput.table budget budget hε
  refine ⟨P,σs,hs,had,hκ,hσ,hσs,?_⟩
  intro Q hwindow E
  refine ⟨fun i ↦ committed_agreement_measurable (E i) (F i),?_⟩
  intro B hB
  rw [inter_iUnion]
  have hi (i : I) : ground.μ.real (B ∩ {ω | ¬committedAgreement (E i) (F i) ω}) ≤
      (F i).count*(ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
        couplingPrice (viewCount Symbol) P σs)*ground.μ.real B := by
    have C:=receiptCoefficients P σs hs ground complete (v i) (F i).initial
      drawView bitGlyph (.write 1 ((F i).initial.view 1)) RandomInput.table (Q i)
    have hz : ∀ᵐ ω ∂ground.μ,generalProgramReady P σs (E i) (F i).initial drawView
        bitGlyph (.write 1 ((F i).initial.view 1)) RandomInput.table 0 ω :=
      Filter.Eventually.of_forall (receipt_initial_ready P σs hs ground complete
      (v i) (F i).initial drawView bitGlyph (.write 1 ((F i).initial.view 1))
      RandomInput.table (Q i))
    exact (committed_native_error P σs hs (E i) (F i) C hz (hwindow i) hB).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg)
  calc
    _ ≤ ∑ i,ground.μ.real (B ∩ {ω | ¬committedAgreement (E i) (F i) ω}) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ i,(F i).count*(ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
      couplingPrice (viewCount Symbol) P σs)*ground.μ.real B :=
        Finset.sum_le_sum (fun i _ ↦ hi i)
    _ = ((budget : ℝ)*ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
      (budget : ℝ)*couplingPrice (viewCount Symbol) P σs)*ground.μ.real B := by
        simp only [budget,Nat.cast_sum,Finset.sum_mul,mul_add]
        simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    _ ≤ ε*ground.μ.real B := mul_le_mul_of_nonneg_right hprice.le measureReal_nonneg

end
end MindFormal.A695LogicPaper.PaperGames
