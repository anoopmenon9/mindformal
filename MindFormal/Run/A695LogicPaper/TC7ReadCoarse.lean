import MindFormal.Run.A695LogicPaper.TC7ReadPool
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set
open scoped BigOperators

def readBase (i : Fin 6) : ℝ := if i=0 ∨ i=1 then 16/7 else if i=2 then 61/7 else 0

def readLevel (i : Fin 6) : ℝ := if i=0 ∨ i=1 then 3/20 else if i=2 then 3/5 else 0

theorem read_base_target (i : Fin 6) :
    normalizedTarget 1 (1/100) readBase i=readLevel i := by
  fin_cases i <;> norm_num [normalizedTarget,pool,readBase,readLevel,Fin.sum_univ_succ]

/-- The signed fine read margins also have a coarse full-pool envelope,
which closes the activity comparison before the fine winner test is used. -/
theorem retained_read_coarse (continued : Bool) (J : Fin 6 → ℝ)
    {D R x : ℝ} (hD : D∈Ioc (0 : ℝ) 1) (hR : R∈Icc (0 : ℝ) (D/10))
    (hx : x∈Icc (1/2 : ℝ) 2) (hJ : ∀ i,0 ≤ J i)
    (hzero : ∀ i : Fin 6,3 ≤ i.val → J i=0)
    (h0 : |J 0-(16/7+(if continued then 1 else -1)*D*x/2)| ≤ D/10000)
    (h1 : |J 1-(16/7+(if continued then 1 else -1)*R*x/2)| ≤ D/10000)
    (h2 : |J 2-61/7| ≤ D/10000) :
    ∀ i,|normalizedTarget 1 (1/100) J i-readLevel i| ≤ 2*D := by
  have hDx : 0 ≤ D*x ∧ D*x ≤ 2*D :=
    ⟨mul_nonneg hD.1.le (by linarith [hx.1]),
      by nlinarith [mul_le_mul_of_nonneg_left hx.2 hD.1.le]⟩
  have hRx : 0 ≤ R*x ∧ R*x ≤ D/5 := by
    constructor
    · exact mul_nonneg hR.1 (by linarith [hx.1])
    · nlinarith [mul_le_mul_of_nonneg_left hx.2 hR.1,hR.2]
  have he0 : |J 0-16/7| ≤ D+D/10000 := by
    cases continued <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h0
    all_goals rw [abs_le] at h0 ⊢
    all_goals constructor <;> nlinarith [h0.1,h0.2]
  have he1 : |J 1-16/7| ≤ D/10+D/10000 := by
    cases continued <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h1
    all_goals rw [abs_le] at h1 ⊢
    all_goals constructor <;> nlinarith [h1.1,h1.2]
  have he3 := hzero 3 (by decide)
  have he4 := hzero 4 (by decide)
  have he5 := hzero 5 (by decide)
  have hsum : (∑ i,|J i-readBase i|) ≤ 2*D := by
    norm_num [Fin.sum_univ_succ,readBase,he3,he4,he5]
    linarith [hD.1]
  intro i
  rw [← read_base_target i]
  have h := normalizedTarget_lipschitz (g:=(1/100 : ℝ)) (by norm_num : (0:ℝ)<1)
    J readBase hJ (fun j ↦ by fin_cases j <;> norm_num [readBase]) i
  norm_num only [one_div_one,one_mul] at h
  exact h.trans hsum

end
end MindFormal.A695LogicPaper.TC7
