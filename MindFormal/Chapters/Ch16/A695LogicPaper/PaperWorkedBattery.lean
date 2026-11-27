import MindFormal.Chapters.Ch16.A695LogicPaper.PaperWorkedPrograms
import MindFormal.Tools.A695LogicPaper.PaperFiniteScores

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open A595Paper RandomInput BooleanArithmetic IntegerProgram
attribute [local instance] Classical.propDecidable Classical.decEq

def workedReport (i : Fin 12) : Bool := decide (3 ≤ i.val%6)
def workedArm (i : Fin 12) : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
def opponentReport (j : Fin 6) : Bool :=
  if j.val < 4 then decide (2 ≤ j.val) else decide (j.val=5)

def workedFocal (i : Fin 12) : Execution :=
  if i.val < 6 then closeFocal (workedReport i) (workedArm i)
  else centFocal (workedReport i) (workedArm i)

def workedRegisters (i : Fin 12) : Fin 2 → ℕ :=
  if i.val < 6 then closeRegisters (workedArm i) else centRegisters (workedArm i)

def workedOpponentRegisters (j : Fin 6) : Fin 2 → ℕ :=
  if j.val < 4 then opponentCloseRegisters else opponentCentRegisters

def workedScore (i : Fin 12) (w : Fin 2 → ℕ) (y : Fin 6 → Fin 2 → ℕ) : ℝ :=
  if i.val < 6 then closenessScore w (fun j ↦
    y ⟨(if workedReport i then 2 else 0)+j.val,by split_ifs <;> omega⟩)
  else centipedeScore w (fun _ ↦ y (if workedReport i then 5 else 4))

/-- Both games, both diagnostic continuations, the simpler/wrong/correct
programs and all six actual opponents form one fixed finite battery. -/
def workedGame : PreparedGame 12 6 where
  focal:=workedFocal
  opponent:=fun j ↦ opponentExecution (opponentReport j)
  focalRegisters:=workedRegisters
  opponentRegisters:=workedOpponentRegisters
  score:=workedScore
  range:=1225
  range_nonnegative:=by norm_num
  score_bounds:=by
    intro i w y
    unfold workedScore
    split
    · exact closeness_score_bounds _ _
    · exact ⟨(centipede_score_bounds _ _).1,
        (centipede_score_bounds _ _).2.trans (by norm_num : (6 : ℝ) ≤ 1225)⟩

def workedReference (i : Fin 12) : ℝ :=
  if i=0 then 1225 else if i=1 then 1225-49/81*(5120/2401)^2
  else if i=2 then 1225 else if i=3 then 1225-400/9
  else if i=4 then 1225-6150400/117649 else if i=5 then 1225
  else if i=6 then 3 else if i=7 then 2 else if i=8 then 4
  else if i=9 then 6 else if i=10 then 2 else 6

theorem worked_reference (i : Fin 12) : workedGame.reference i=workedReference i := by
  fin_cases i <;> norm_num [PreparedGame.reference,workedGame,workedReference,workedScore,
    workedFocal,workedRegisters,workedOpponentRegisters,workedReport,workedArm,opponentReport,
    close_words,cent_words,opponent_close_words,opponent_cent_words,
    closenessScore,centipedeScore,submitted,closenessLoss,responseFactor,closeWords,centWords]

/-- Same diagnostic data in each comparison, and four strictly positive
net-error margins, before any favorable native outcome is considered. -/
def workedPairs (k : Fin 4) : Fin 12 × Fin 12 :=
  if k=0 then (3,4) else if k=1 then (6,7) else if k=2 then (5,3) else (8,6)

theorem worked_margins (k : Fin 4) :
    (9/10 : ℝ) ≤ workedGame.reference (workedPairs k).1-
      workedGame.reference (workedPairs k).2-
        workedGame.range*(1/100000)-workedGame.range*(1/100000) := by
  rw [worked_reference,worked_reference]
  fin_cases k <;> norm_num [workedPairs,workedReference,workedGame]


/-- The focal native start mark and primitive interpreter are common to
every arm, depth, game and diagnostic value in the battery. -/
theorem worked_common_start (i : Fin 12) : (workedGame.focal i).initial.view 1=bankGlyph := by
  change (workedFocal i).initial.view 1=bankGlyph
  unfold workedFocal
  split <;> exact arithmetic_initial_center _

theorem diagnostic_changes_computation :
    (closeFocal false 2).arithmetic.commands=(closeFocal true 2).arithmetic.commands ∧
    (centFocal false 2).arithmetic.commands=(centFocal true 2).arithmetic.commands ∧
    closeWords false 2 0=0 ∧ closeWords true 2 0=80 ∧
    centWords false 2 1=1 ∧ centWords true 2 1=0 ∧
    (closenessCommands 5).length=(closenessCommands 0).length+10 ∧
    (simpleCentipede false).commands.length<centipedeCommands.length := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,by decide⟩
  rw [closeness_length,closeness_length]

end
end MindFormal.A695LogicPaper.PaperGames
