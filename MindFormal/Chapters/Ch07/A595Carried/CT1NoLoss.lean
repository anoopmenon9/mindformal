import MindFormal.Chapters.Ch07.A595Carried.CT1Restoration

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1.Embedded
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def noLoss : Bank 6 := clique parent (13/90)

theorem noLoss_calendar : idealBank [acquisition,acquisition]=noLoss := by
  change holdMap (level parent (1/5)) parentDose (holdMap (level parent (1/5)) parentDose 0)=noLoss
  rw [parent_acquisition]
  unfold initial
  rw [hold_clique parent (by simp [parent]) (by norm_num)]
  norm_num [parent,parentDose,noLoss]
  rw [show -((1/5 : ℝ)*(5*Real.log (9/4))) = -Real.log (9/4) by ring,
    Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

theorem noLoss_block : noLoss=blockBank parentE (13/90) 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [noLoss,clique,parent,blockBank,parentE,finSumFinEquiv,Fin.addCases]

theorem noLoss_view_recruits (S : Finset (Fin 5)) (hS : S.card=2) :
    Recruitment (13/90) (sparseLaunch S (1/50)) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    unfold sparseLaunch
    split_ifs <;> norm_num
  · rw [sparseLaunch_sum,hS]
    norm_num [symD0,symD1]
  · norm_num [symD0,symD1]

theorem noLoss_return_recruits : Recruitment (13/90) (![1/5,0,0,0,0] : Fin 5 → ℝ) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    fin_cases i <;> norm_num
  · norm_num [symD0,symD1,Fin.sum_univ_succ]
  · norm_num [symD0,symD1]

end
end MindFormal.A595Carried.CT1.Embedded
