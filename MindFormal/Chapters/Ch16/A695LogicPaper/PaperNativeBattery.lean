import MindFormal.Chapters.Ch16.A695LogicPaper.PaperNativeExecution
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperGameBattery

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
local instance paperNativeBatteryLocal1 : DecidableEq Symbol:=Classical.decEq Symbol

/-- All participant operations share one parameter choice. Joint error is
charged by a finite union on the complete original ground; no independence
of participant success events is required. The inputs are pure, proved finite
algorithms, and not native success/diagnostic events. -/
theorem finite_native_execution {I Ω : Type*} [Finite I] [MeasurableSpace Ω]
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
    (complete : CompletedEquationGround ground) (F : I → Execution)
    (v : I → Fin (viewCount Symbol+4) → PageFamily.Values) {ε : ℝ} (hε : 0<ε) :
    ∃ (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs),
      InstanceAdmission (drawMind P σs) ∧ P.parameters.κ=gameDelivery (viewCount Symbol) ∧
      0<P.parameters.σ ∧ 0<σs ∧
      (∀ i,MeasurableSet {ω | arithmeticAgreement P σs hs ground complete (v i) (F i) ω}) ∧
      ∀ B : Set Ω,MeasurableSet[ground.filtration 0] B →
        ground.μ.real (B ∩ ⋃ i,{ω | ¬arithmeticAgreement P σs hs ground complete
          (v i) (F i) ω}) ≤ ε*ground.μ.real B := by
  let : Fintype I:=Fintype.ofFinite I
  let := ground.probability
  let budget:=∑ i,(F i).count
  obtain ⟨P,σs,hs,had,hκ,hσ,hσs,hprice,_⟩:=game_native_battery ground complete
    drawView bitGlyph (.move false) RandomInput.table budget budget hε
  refine ⟨P,σs,hs,had,hκ,hσ,hσs,fun i ↦
    arithmetic_agreement_measurable P σs hs ground complete (v i) (F i),?_⟩
  intro B hB
  have hu : B ∩ (⋃ i,{ω | ¬arithmeticAgreement P σs hs ground complete (v i) (F i) ω})=
      ⋃ i,B ∩ {ω | ¬arithmeticAgreement P σs hs ground complete (v i) (F i) ω} :=
    inter_iUnion _ _
  rw [hu]
  have hi (i : I) : ground.μ.real (B ∩ {ω | ¬arithmeticAgreement P σs hs ground complete
      (v i) (F i) ω}) ≤
      (F i).count*(ordinaryPrice (viewCount Symbol) P.K P.parameters.σ+
        couplingPrice (viewCount Symbol) P σs)*ground.μ.real B :=
    (arithmetic_native_error P σs hs ground complete (v i) (F i) hB).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg)
  calc
    _ ≤ ∑ i,ground.μ.real (B ∩ {ω | ¬arithmeticAgreement P σs hs ground complete
      (v i) (F i) ω}) := measureReal_iUnion_fintype_le _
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
