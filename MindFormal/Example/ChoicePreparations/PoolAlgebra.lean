import MindFormal.Equations.FiniteRaceTransfer
import MindFormal.Equations.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Pool
noncomputable section
open Set
open scoped BigOperators

/-- PI6.1's comparison uses the complete pool, including its baseline. -/
def difference (bM bH zM zH g P : ℝ) : ℝ := bH*zM-bM*zH-g*P*(bH-bM)

theorem pair_iff {bM bH zM zH g P : ℝ} (hP : 0<P) :
    bM*(zH/P-g)<bH*(zM/P-g) ↔ 0<difference bM bH zM zH g P := by
  have he : difference bM bH zM zH g P =
      P*(bH*(zM/P-g)-bM*(zH/P-g)) := by
    unfold difference
    field_simp
    ring
  rw [he,mul_pos_iff_of_pos_left hP]
  exact sub_pos.symm

theorem decreases {bM bH zM zH g P Q : ℝ} (hg : 0<g)
    (hb : bM<bH) (hPQ : P<Q) :
    difference bM bH zM zH g Q < difference bM bH zM zH g P := by
  have hp := mul_pos (mul_pos hg (sub_pos.mpr hPQ)) (sub_pos.mpr hb)
  unfold difference
  nlinarith

theorem crossing {bM bH zM zH g P : ℝ} (hg : 0<g) (hb : bM<bH) :
    0<difference bM bH zM zH g P ↔
      P<(bH*zM-bM*zH)/(g*(bH-bM)) := by
  rw [lt_div_iff₀ (mul_pos hg (sub_pos.mpr hb))]
  unfold difference
  constructor <;> intro h <;> nlinarith

theorem equal_requirements (b zM zH g P : ℝ) :
    difference b b zM zH g P=b*(zM-zH) := by unfold difference; ring

theorem matched_pool (bM bH zM zH g P : ℝ) :
    difference bM bH zM zH g P-difference bM bH zM zH g P=0 := sub_self _

/-- One fixed set of learned pairs, L,M,H,F, is used in both menus. -/
def support (i : Fin 4) : ℝ := if i=0 then 1/10 else if i=1 then 1 else 8/5
def need (i : Fin 4) : ℝ := if i=1 then 1/10 else if i=2 then 1/5 else 1
def menu (extreme : Bool) : Finset (Fin 4) := if extreme then {1,2,3} else {0,1,2}
def loads (extreme : Bool) (i : Fin 4) : ℝ := if i ∈ menu extreme then support i else 0
def target (extreme : Bool) : Fin 4 → ℝ := normalizedTarget (3/10) (1/10) (loads extreme)
def winner (extreme : Bool) : Fin 4 := if extreme then 2 else 1

theorem pools : pool (3/10) (loads false)=3 ∧ pool (3/10) (loads true)=9/2 := by
  norm_num [pool,loads,menu,support,Fin.sum_univ_succ]

theorem targets :
    target false 0=0 ∧ target false 1=7/30 ∧ target false 2=13/30 ∧ target false 3=0 ∧
    target true 0=0 ∧ target true 1=11/90 ∧ target true 2=23/90 ∧ target true 3=23/90 := by
  norm_num [target,normalizedTarget,pool,loads,menu,support,Fin.sum_univ_succ]

theorem all_targets (m : Bool) (i : Fin 4) :
    target m i = if m then (if i=0 then 0 else if i=1 then 11/90 else 23/90)
      else (if i=1 then 7/30 else if i=2 then 13/30 else 0) := by
  cases m <;> fin_cases i <;>
    norm_num [target,normalizedTarget,pool,loads,menu,support,Fin.sum_univ_succ]

theorem ratios : target false 1/need 1=7/3 ∧ target false 2/need 2=13/6 ∧
    target true 1/need 1=11/9 ∧ target true 2/need 2=23/18 := by
  norm_num [all_targets,need]

theorem root_and_direction :
    ((1/5:ℝ)*1-(1/10)*(8/5))/((1/10)*(1/5-1/10))=4 ∧
    difference (1/10) (1/5) 1 (8/5) (1/10) 3=1/100 ∧
    difference (1/10) (1/5) 1 (8/5) (1/10) (9/2)= -(1/200) := by
  norm_num [difference]

theorem endpoints : target false 0=0 ∧ target true 3<need 3 := by
  norm_num [all_targets,need]

/-- The source's exact error-dependent pair gaps. -/
theorem pair_gaps (e : ℝ) :
    (need 2-e)*target false 1-(need 1+e)*target false 2=1/300-e*(2/3) ∧
    (need 1-e)*target true 2-(need 2+e)*target true 1=1/900-e*(17/45) := by
  norm_num [all_targets,need]
  constructor <;> ring

/-- The .0025 reserve pays both pair margins, all endpoint rivals and
every unoffered zero-target reference output. -/
theorem pair_margins {e : ℝ} (he : e<1/400) (m : Bool) :
    (∀ i, e<need i) ∧ ∀ j, j≠winner m → 0<target m j →
      (need (winner m)+e)*target m j<(need j-e)*target m (winner m) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [need] <;> linarith
  · intro j hj hT
    cases m <;> fin_cases j <;> norm_num [winner,all_targets,need] at * <;> linarith

theorem exp_three : Real.exp (-3) ≤ 1/10 := by
  have hp : (10:ℝ) ≤ Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤3) 4
    norm_num [Finset.sum_range_succ] at h
    linarith
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hp

theorem deadlines {e : ℝ} (he : e<1/400) (m : Bool) :
    need (winner m)+e<referenceActivity 1 (target m (winner m)) 0 3 := by
  have hx := exp_three
  cases m <;> norm_num [winner,all_targets,need,referenceActivity] at * <;> linarith

theorem exact_times :
    passageTime 1 (target false 1) 0 (need 1)=Real.log (7/4) ∧
    passageTime 1 (target false 2) 0 (need 2)=Real.log (13/7) ∧
    passageTime 1 (target true 1) 0 (need 1)=Real.log (11/2) ∧
    passageTime 1 (target true 2) 0 (need 2)=Real.log (23/5) := by
  norm_num [passageTime,all_targets,need]

theorem time_order : Real.log (7/4)<Real.log (13/7) ∧
    Real.log (23/5)<Real.log (11/2) ∧ Real.log (13/7)<3 ∧ Real.log (11/2)<3 := by
  have hexp : (11/2:ℝ)<Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤3) 3
    norm_num [Finset.sum_range_succ] at h
    linarith
  refine ⟨Real.log_lt_log (by norm_num) (by norm_num),
    Real.log_lt_log (by norm_num) (by norm_num),?_,?_⟩
  · exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
  · exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp

end
end MindFormal.ChoicePreparations.Pool
