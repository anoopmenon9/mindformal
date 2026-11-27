import MindFormal.Example.CashDirect.Activity

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def command : Fin 2 ↪ Content := ⟨fun i ↦ i.castAdd 2,Fin.castAdd_injective 2 2⟩
def readAt (j : Fin 3) (i : Fin 2) : ℝ := if i=0 then 1/5 else localRead (queryMoney j)
def needAt (j : Fin 3) (i : Fin 2) : ℝ := 3/10-readAt j i
def winnerAt (changed : Bool) (j : Fin 3) : Fin 2 :=
  if j=0 then 1 else if j=1 then 0 else winner changed

theorem mean_need (i : Fin 2) : needAt 2 i = need i := by
  fin_cases i <;> norm_num [needAt,readAt,need,queryMoney,localRead,baseline,scale,
    amountRead,meanAmount]

theorem race_margins (changed : Bool) (j : Fin 3) :
    (∀ i, (1/100000:ℝ) < needAt j i) ∧
    (∀ i, 0 < target (frame changed j) i) ∧
    (∀ i, i ≠ winnerAt changed j →
      (needAt j (winnerAt changed j)+1/100000)*target (frame changed j) i <
        (needAt j i-1/100000)*target (frame changed j) (winnerAt changed j)) := by
  cases changed <;> fin_cases j <;>
    norm_num [winnerAt,frame,winner,needAt,readAt,target,queryMoney,queryAmount,
      localRead,baseline,scale,amountRead,meanAmount]

theorem race_deadline (changed : Bool) (j : Fin 3) :
    needAt j (winnerAt changed j)+1/100000 ≤
      referenceActivity 100000000 (target (frame changed j) (winnerAt changed j))
        0 queryLength := by
  have he := exp_three
  cases changed <;> fin_cases j <;>
    norm_num [winnerAt,frame,winner,needAt,readAt,target,queryMoney,queryAmount,
      localRead,baseline,scale,amountRead,meanAmount,referenceActivity,queryLength] <;>
    linarith

theorem reference_bound (i : Content) (b : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    |referenceValue i b t| ≤ 21/100 := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have he0 := Real.exp_pos (-t)
  fin_cases i <;> fin_cases b <;>
    norm_num [referenceValue,localRead,queryAmount,baseline,scale,amountRead,
      abs_mul,abs_of_pos he0]
  all_goals linarith

theorem reference_lipschitz (i : Content) (b : Fin 2) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) :
    |referenceValue i b t-referenceValue i b a| ≤ t-a := by
  have hd (s : ℝ) (hs : s ∈ Icc a t) : |referenceDerivative i b s| ≤ 1 := by
    have hv := reference_bound i b (ha.trans hs.1)
    have hk : |referenceRate b| ≤ 2 := by fin_cases b <;> norm_num [referenceRate]
    unfold referenceDerivative
    split_ifs
    · rw [abs_mul,abs_neg]
      exact (mul_le_mul hk hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · norm_num
  have hi : (∫ s in a..t, referenceDerivative i b s) =
      referenceValue i b t-referenceValue i b a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ reference_deriv i b s)
      ((reference_derivative_continuous i b).intervalIntegrable _ _)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := referenceDerivative i b) (a := a) (b := t) (C := 1) (by
      intro s hs
      rw [uIoc_of_le hat] at hs
      simpa only [Real.norm_eq_abs] using hd s ⟨hs.1.le,hs.2⟩)
  simpa only [hi,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hat),one_mul] using hn

theorem reference_read_at (j : Fin 3) (i : Fin 2) :
    referenceValue (command i) 0 (queryStart j) = readAt j i := by
  fin_cases i
  · norm_num [command,readAt,referenceValue]
  · exact reference_query_read j

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω

theorem query_score (hω : GoodRun G hG changed ω) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (queryStart j) (queryStart j+queryLength)) (i : Fin 2) :
    |(R).reads.scores false ((R).realPath t) (command i)-
      (referenceActivity 100000000 (target (frame changed j) i) 0 (t-queryStart j)+
        3/10-needAt j i)| ≤ 1/100000 := by
  have htime : t ∈ Icc (0:ℝ) horizon :=
    ⟨(start_nonneg j).trans ht.1,ht.2.trans (window_horizon j).le⟩
  have hx := query_activity G hG changed ω hω j ht i
  change |mindActivity ((R).state t) (command i)-
    referenceActivity 100000000 (target (frame changed j) i) 0 (t-queryStart j)| ≤
      1/50000000 at hx
  have hv0 := value_retention G hG changed ω hω htime (command i) 0
  have hv1 := value_retention G hG changed ω hω htime (command i) 1
  have hvref := reference_lipschitz (command i) 0 (start_nonneg j) ht.1
  rw [reference_read_at] at hvref
  have href1 : referenceValue (command i) 1 t=0 := by simp [referenceValue]
  rw [href1,sub_zero] at hv1
  have ho : (R).reads.scores false ((R).realPath t) (command i) =
      mindActivity ((R).state t) (command i)+mindValue ((R).state t) (command i) 0 ()-
        mindValue ((R).state t) (command i) 1 () := output_read _ _
  rw [ho]
  dsimp only [needAt]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,
    (abs_le.mp hv0).1,(abs_le.mp hv0).2,(abs_le.mp hv1).1,(abs_le.mp hv1).2,
    (abs_le.mp hvref).1,(abs_le.mp hvref).2,ht.2,
    show queryLength = (3/100000000:ℝ) from rfl]

theorem quiet_score (hω : GoodRun G hG changed ω) (j : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (queryStart j.castSucc+queryLength+1/1000) (queryStart j.succ))
    (i : Fin 2) : (R).reads.scores false ((R).realPath t) (command i) < 3/10 := by
  have hx := quiet_activity G hG changed ω hω j ht (command i)
  have ht0 : 0 ≤ t := by
    have hn := start_nonneg j.castSucc
    have hq : 0 ≤ queryLength := by norm_num [queryLength]
    linarith [ht.1]
  have htH : t ≤ (horizon:ℝ) := by
    have hh := window_horizon j.succ
    have hq : 0 ≤ queryLength := by norm_num [queryLength]
    linarith [ht.2]
  have hv0 := value_retention G hG changed ω hω ⟨ht0,htH⟩ (command i) 0
  have hv1 := value_retention G hG changed ω hω ⟨ht0,htH⟩ (command i) 1
  have hr0 := reference_bound (command i) 0 ht0
  have hr1 : referenceValue (command i) 1 t=0 := by simp [referenceValue]
  rw [hr1,sub_zero] at hv1
  change mind.reads.scores false ((R).realPath t) (command i) < _
  rw [output_read]
  change mindActivity ((R).state t) (command i)+mindValue ((R).state t) (command i) 0 ()-
    mindValue ((R).state t) (command i) 1 () < _
  linarith [(abs_le.mp hv0).2,(abs_le.mp hv1).1,(abs_le.mp hr0).2]

end
end MindFormal.CashDirect
