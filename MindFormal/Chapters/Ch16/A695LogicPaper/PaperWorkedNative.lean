import MindFormal.Chapters.Ch16.A695LogicPaper.PaperWorkedBattery
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperEpisodeGain
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperDiagnosticBinding

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Ω : Type*} [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount Symbol+4) → PageFamily.Values) (Λ : ℝ) (hΛ : 0 ≤ Λ)

def actualOpponentDiagnostic (j : Fin 6) (ω : Ω) : Bool :=
  let F:=opponentExecution (opponentReport j)
  readDiagnostic ((receivedPaper
    (workedGame.opponentRun P σs hs ground complete (fun _ ↦ v) Λ hΛ j)
    F.initial (drawDecode bitGlyph (.write 1 (F.initial.view 1)) RandomInput.table) ω 0).view 1)

/-- The disclosed bit is read from the actual opponent run used in this
same finite game, before that run's later arithmetic and submission. -/
theorem worked_opponent_diagnostic (j : Fin 6) (ω : Ω) :
    actualOpponentDiagnostic P σs hs ground complete v Λ hΛ j ω=opponentReport j := by
  let b:=opponentReport j
  let Q:=workedGame.quiet ground Λ hΛ (.inr j)
  have hd:=receipt_diagnostic_record P σs hs ground complete v b Q ω
  change readDiagnostic ((receivedPaper
    (receiptExperiment P σs hs ground complete v (Execution.initial (opponentExecution b))
      drawView bitGlyph (.write 1 (Tape.view (Execution.initial (opponentExecution b)) 1))
      RandomInput.table Q)
    (opponentExecution b).initial
    (drawDecode bitGlyph (.write 1 ((opponentExecution b).initial.view 1)) RandomInput.table)
    ω 0).view 1)=b
  rw [hd.2.2,(opponent_diagnostic_bit b).1,read_diagnostic_bit]

/-- The focal paper data is the actual prior disclosure, with finite
prepared meanings 0/20 and Take/Pass. The same code scans this bit and
performs the response arithmetic; an optimal reply is not input data. -/
theorem worked_data_binding (b : Bool) (ω : Ω) :
    forecastInput b 9=(actualOpponentDiagnostic P σs hs ground complete v Λ hΛ
      (if b then 2 else 0) ω).toNat ∧
    centipedeInput b 8=(actualOpponentDiagnostic P σs hs ground complete v Λ hΛ
      (if b then 5 else 4) ω).toNat := by
  rw [worked_opponent_diagnostic,worked_opponent_diagnostic]
  cases b <;> exact ⟨rfl,rfl⟩

omit P σs hs Λ hΛ in
/-- One admitted fixed-strength positive-noise mind, one complete neural
start, and one declared prize scale serve all twelve focal programs and six
opponents. Both wrong prescriptions lose and both diagnostic corrections
improve total physical payment. All eighteen complete prefixes are charged
in the joint conditional error bill; processing includes failures and every
waiting interval before the physical reward pulse. -/
theorem worked_native_comparisons :
    ∃ (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
      (Λ : ℝ) (hΛ : 0 < Λ),
      InstanceAdmission (drawMind P σs) ∧ P.parameters.κ=gameDelivery (viewCount Symbol) ∧
      0 < P.parameters.σ ∧ 0 < σs ∧
      (∀ B : Set Ω,MeasurableSet[ground.filtration 0] B →
        ground.μ.real (B ∩ workedGame.bad P σs hs ground complete (fun _ ↦ v) Λ hΛ.le) ≤
          (1/100000)*ground.μ.real B) ∧
      (∀ k : Fin 4,
        (∫ ω,workedGame.total P σs hs ground complete (fun _ ↦ v) Λ hΛ.le
          (workedPairs k).2 ω ∂ground.μ)<
        (∫ ω,workedGame.total P σs hs ground complete (fun _ ↦ v) Λ hΛ.le
          (workedPairs k).1 ω ∂ground.μ)) ∧
      (∀ i : Fin 12,∀ᵐ ω ∂ground.μ,
        workedGame.total P σs hs ground complete (fun _ ↦ v) Λ hΛ.le i ω=
        (∫ t in Ioc (workedGame.paymentTime : ℝ) (workedGame.paymentTime+1),
          P.parameters.κ (((workedGame.run P σs hs ground complete (fun _ ↦ v) Λ hΛ.le
            (.inl i)).supportHistory ω).input t) 0-
          P.parameters.κ (((workedGame.run P σs hs ground complete (fun _ ↦ v) Λ hΛ.le
            (.inl i)).supportHistory ω).input t) 1)-
          workedGame.loss P σs hs ground complete (fun _ ↦ v) Λ hΛ.le i ω) ∧
      ∀ b ω,forecastInput b 9=(actualOpponentDiagnostic P σs hs ground complete v Λ hΛ.le
          (if b then 2 else 0) ω).toNat ∧
        centipedeInput b 8=(actualOpponentDiagnostic P σs hs ground complete v Λ hΛ.le
          (if b then 5 else 4) ω).toNat := by
  obtain ⟨P,σs,hs,Λ,hΛ,had,hκ,hσ,hσs,hbad,hgain⟩:=
    workedGame.native_episode_gain ground complete (fun _ ↦ v) workedPairs
      (ε:=1/100000) (δ:=9/10) (by norm_num) (by norm_num) worked_margins
  exact ⟨P,σs,hs,Λ,hΛ,had,hκ,hσ,hσs,hbad,hgain,
    workedGame.physical_total P σs hs ground complete (fun _ ↦ v) Λ hΛ.le hκ,
    worked_data_binding P σs hs ground complete v Λ hΛ.le⟩

end
end MindFormal.A695LogicPaper.PaperGames
