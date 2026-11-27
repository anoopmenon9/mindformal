import MindFormal.Tools.SecurityGrid.Finite
import MindFormal.Tools.A695LogicPaper.ActionPayment
import MindFormal.Tools.A695LogicPaper.SecurityEnumeration

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PublicDraw
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def pay (a b : Fin 2) : ℝ := if a=b then -1 else 1

def table (a b : Fin 2) : ℚ := if a=b then -1 else 1

theorem pay_value : MindFormal.Security.value pay=0 := by
  have hu : MindFormal.Security.worst pay (fun _ ↦ 1/2)=0 := by
    norm_num [MindFormal.Security.worst,MindFormal.Security.column,pay,Fin.sum_univ_succ,
      Finset.univ_fin2]
  have hlo := MindFormal.Security.worst_le_value pay (fun _ ↦ 1/2)
    ⟨fun _ ↦ by norm_num,by norm_num [Fin.sum_univ_succ]⟩
  rw [hu] at hlo
  have h₀ := MindFormal.Security.worst_le pay (MindFormal.Security.optimizer pay) 0
  have h₁ := MindFormal.Security.worst_le pay (MindFormal.Security.optimizer pay) 1
  change MindFormal.Security.value pay≤_ at h₀ h₁
  norm_num [MindFormal.Security.column,pay,Fin.sum_univ_succ] at h₀ h₁
  exact le_antisymm (by linarith) hlo

theorem minimumColumn_formula (u : Fin 2 → ℕ) :
    SecurityProgram.minimumColumn table u=min (-(u 0 : ℚ)+u 1) ((u 0 : ℚ)-u 1) := by
  change (Finset.univ : Finset (Fin 2)).inf' _ _=_
  simp only [Finset.univ_fin2]
  norm_num [SecurityProgram.columnSum,table,Fin.sum_univ_succ,sub_eq_add_neg]

theorem optimizer_counts : SecurityProgram.optimize table 2=![1,1] := by
  funext i
  fin_cases i <;>
    norm_num [SecurityProgram.optimize,SecurityProgram.counterTuples,
      SecurityProgram.keepBetter,SecurityProgram.firstCounts,minimumColumn_formula,
      Nat.reduceAdd,Fin.sum_univ_succ,List.range_succ,List.flatMap_cons,List.flatMap_nil,
      List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,List.append_assoc]

/-- Literal agreement between two copied native action words gives the
losing matching-pennies profile. Invalid or absent submissions receive the
same declared lower score; no intended row is substituted for a written row. -/
theorem copied_score {Ω : Type*} (A : Ω → Option (Fin 2)) (ω : Ω) :
    SecurityProgram.actionPayment A (fun ω ↦ (A ω).getD 0) pay (-1) ω=-1 := by
  cases h : A ω with
  | none => simp [SecurityProgram.actionPayment,h]
  | some a => simp [SecurityProgram.actionPayment,h,pay]

end
end MindFormal.A695LogicPaper.PublicDraw
