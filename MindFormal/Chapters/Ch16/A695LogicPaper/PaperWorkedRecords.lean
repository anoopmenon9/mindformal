import MindFormal.Chapters.Ch16.A695LogicPaper.PaperWorkedNative

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic IntegerProgram
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Ω : Type*} [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount Symbol+4) → PageFamily.Values) (Λ : ℝ) (hΛ : 0 ≤ Λ)
  (ω : Ω) (hg : ω∉workedGame.bad P σs hs ground complete (fun _ ↦ v) Λ hΛ)
include hg

/-- The common good event identifies every register of each actual native
paper submission, including registers not used by the game's scorer. -/
theorem worked_register (i : Fin 12) (r : ℕ) :
    committedInteger (workedGame.run P σs hs ground complete (fun _ ↦ v) Λ hΛ (.inl i))
      (workedGame.focal i) ω r=
        evaluate (workedGame.focal i).arithmetic.commands
          (workedGame.focal i).arithmetic.input r := by
  have h : committedAgreement
      (workedGame.run P σs hs ground complete (fun _ ↦ v) Λ hΛ (.inl i))
      (workedGame.programs (.inl i)) ω := by
    by_contra hn
    exact hg (mem_iUnion.mpr ⟨Sum.inl i,hn⟩)
  exact h r

/-- Every one of the five performed closeness forecasts is still a
literal native numerator/denominator record at the actual deadline. -/
theorem worked_retained_forecasts (j : ℕ) (hj : j ≤ 5) :
    let E:=workedGame.run P σs hs ground complete (fun _ ↦ v) Λ hΛ (.inl 4)
    let F:=workedGame.focal 4
    committedInteger E F ω (numeratorReg j)=35*4^j ∧
      committedInteger E F ω (denominatorReg j)=7^j := by
  dsimp only
  rw [worked_register P σs hs ground complete v Λ hΛ ω hg 4 (numeratorReg j),
    worked_register P σs hs ground complete v Λ hΛ ω hg 4 (denominatorReg j)]
  exact closeness_retains 5 true j hj

/-- The actual centipede paper retains the conditional continuation
forecasts, both selected actions and all four backward comparisons. -/
theorem worked_retained_centipede (b : Bool) :
    let i : Fin 12:=if b then 11 else 8
    let read:=committedInteger
      (workedGame.run P σs hs ground complete (fun _ ↦ v) Λ hΛ (.inl i))
      (workedGame.focal i) ω
    read 11=3+3*b.toNat ∧ read 13=(if b then 6 else 4) ∧
    read 16=(if b then 6 else 4) ∧ read 17=1 ∧ read 18=(if b then 0 else 1) ∧
    read 19=1 ∧ read 20=1 ∧ read 21=1 ∧ read 22=1 := by
  let i : Fin 12:=if b then 11 else 8
  have hc : (workedGame.focal i).arithmetic.commands=centipedeCommands ∧
      (workedGame.focal i).arithmetic.input=centipedeInput b := by
    cases b <;> norm_num [i,workedGame,workedFocal,workedReport,workedArm,centFocal,
      Execution.ordinary,centipedeArithmetic,boundedArithmetic]
  have he : committedInteger
      (workedGame.run P σs hs ground complete (fun _ ↦ v) Λ hΛ (.inl i))
      (workedGame.focal i) ω=evaluate centipedeCommands (centipedeInput b) := by
    funext r
    have h:=worked_register P σs hs ground complete v Λ hΛ ω hg i r
    rw [hc.1,hc.2] at h
    exact h
  dsimp only
  rw [he]
  exact centipede_commands_correct b

end
end MindFormal.A695LogicPaper.PaperGames
