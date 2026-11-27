import MindFormal.Chapters.Ch07.A595Carried.CT1EmbeddedCalendar
import MindFormal.Chapters.Ch07.A595Carried.CT1SymmetricBattery

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1.Embedded
noncomputable section
open Set Filter
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def parentE : Fin 6 ≃ Fin 5 ⊕ Fin 1 := (finSumFinEquiv (m := 5) (n := 1)).symm
def retainedE : Fin 6 ≃ Fin 3 ⊕ Fin 3 := (finSumFinEquiv (m := 3) (n := 3)).symm
def childE : Fin 6 ≃ Fin 3 ⊕ Fin 3 :=
  ((Equiv.swap 0 3).trans ((Equiv.swap 1 4).trans (Equiv.swap 2 5))).trans retainedE
def pairE : Fin 6 ≃ Fin 2 ⊕ Fin 4 :=
  ((Equiv.swap 0 3).trans (Equiv.swap 1 4)).trans (finSumFinEquiv (m := 2) (n := 4)).symm

theorem initial_block : initial=blockBank parentE (1/10) 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [initial,clique,parent,blockBank,parentE,finSumFinEquiv,Fin.addCases]

theorem shedding_retained_block :
    afterShedding=blockBank retainedE (3/16) (clique {0,1} (1/10)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [afterShedding,retainedOnly,clique,retained,blockBank,retainedE,finSumFinEquiv,Fin.addCases]

theorem low_retained_block : low=blockBank retainedE (3/16) (clique Finset.univ (3/50)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [low,retainedOnly,clique,retained,child,blockBank,retainedE,finSumFinEquiv,Fin.addCases]

theorem high_retained_block : high=blockBank retainedE (3/16) (clique Finset.univ (1/10)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [high,retainedOnly,clique,retained,child,blockBank,retainedE,finSumFinEquiv,Fin.addCases]

theorem low_child_block : low=blockBank childE (3/50) (clique Finset.univ (3/16)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [low,retainedOnly,clique,retained,child,blockBank,childE,retainedE,
      finSumFinEquiv,Fin.addCases,Equiv.swap_apply_def]

theorem high_child_block : high=blockBank childE (1/10) (clique Finset.univ (3/16)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [high,retainedOnly,clique,retained,child,blockBank,childE,retainedE,
      finSumFinEquiv,Fin.addCases,Equiv.swap_apply_def]

theorem shedding_pair_block : afterShedding=blockBank pairE (1/10) (clique {0,1,2} (3/16)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [afterShedding,retainedOnly,clique,retained,blockBank,pairE,
      finSumFinEquiv,Fin.addCases,Equiv.swap_apply_def]

def Recruitment {M : ℕ} (w : ℝ) (z : Fin M → ℝ) : Prop :=
  ∃ x : Fin M → ℝ → ℝ,SymSystemSolution 1 0 w (17/1000) (1/10) x ∧
    (∀ i,x i 0=z i) ∧ ∃ δ : ℝ,0 < δ ∧ ∃ T : ℝ,1 ≤ T ∧
      ∀ t : ℝ,T ≤ t → ∀ i,1/50+δ < x i t

theorem parent_view_recruits (S : Finset (Fin 5)) (hS : S.card=2) :
    Recruitment (1/10) (sparseLaunch S (1/50)) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    unfold sparseLaunch
    split_ifs <;> norm_num
  · rw [sparseLaunch_sum,hS]
    norm_num [symD0,symD1]
  · norm_num [symD0,symD1]

theorem retained_view_recruits (S : Finset (Fin 3)) (hS : S.card=2) :
    Recruitment (3/16) (sparseLaunch S (1/50)) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    unfold sparseLaunch
    split_ifs <;> norm_num
  · rw [sparseLaunch_sum,hS]
    norm_num [symD0,symD1]
  · norm_num [symD0,symD1]

theorem child_view_recruits (S : Finset (Fin 3)) (hS : S.card=2) :
    Recruitment (1/10) (sparseLaunch S (1/50)) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    unfold sparseLaunch
    split_ifs <;> norm_num
  · rw [sparseLaunch_sum,hS]
    norm_num [symD0,symD1]
  · norm_num [symD0,symD1]

theorem parent_return_recruits : Recruitment (1/10) (![1/5,0,0,0,0] : Fin 5 → ℝ) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    fin_cases i <;> norm_num
  · norm_num [symD0,symD1,Fin.sum_univ_succ]
  · norm_num [symD0,symD1]

theorem retained_return_recruits : Recruitment (3/16) (![1/5,0,0] : Fin 3 → ℝ) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    fin_cases i <;> norm_num
  · norm_num [symD0,symD1,Fin.sum_univ_succ]
  · norm_num [symD0,symD1]

theorem child_return_recruits : Recruitment (1/10) (![0,0,1/5] : Fin 3 → ℝ) := by
  apply symmetric_recruitment (by norm_num) (by norm_num)
    (by norm_num [symD1]) (by norm_num [symD0,symD1])
  · intro i
    fin_cases i <;> norm_num
  · norm_num [symD0,symD1,Fin.sum_univ_succ]
  · norm_num [symD0,symD1]

end
end MindFormal.A595Carried.CT1.Embedded
