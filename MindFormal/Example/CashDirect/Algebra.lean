import MindFormal.Equations.FirstCrossing

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set
open scoped BigOperators

/-- FF1.5 keeps these two learned requirements when the prompt changes. -/
def need (i : Fin 2) : ℝ := if i = 0 then 1/10 else 3/25

def target (changed : Bool) (i : Fin 2) : ℝ :=
  if changed then (if i = 0 then 3/20 else 6/25) else 1/5

def winner (changed : Bool) : Fin 2 := if changed then 1 else 0

/-- The third contributor and the strictly positive floor are both included. -/
def support (changed : Bool) (i : Fin 3) : ℝ :=
  if i = 0 then (if changed then 1/4 else 3/10)
  else if i = 1 then (if changed then 17/50 else 3/10)
  else if changed then 21/100 else 1/5

theorem full_pool (changed : Bool) : pool (1/5) (support changed) = 1 := by
  cases changed <;> norm_num [pool, support, Fin.sum_univ_succ]

theorem transformed_targets (changed : Bool) (i : Fin 2) :
    normalizedTarget (1/5) (1/10) (support changed) i.castSucc = target changed i := by
  cases changed <;> fin_cases i <;>
    norm_num [normalizedTarget, full_pool, support, target]

theorem complete_residual : (1/5 : ℝ) + support true 2 = 41/100 := by
  norm_num [support]

theorem ratios :
    target false 0 / need 0 = 2 ∧ target false 1 / need 1 = 5/3 ∧
    target true 0 / need 0 = 3/2 ∧ target true 1 / need 1 = 2 := by
  norm_num [target, need]

theorem exact_times (ν : ℝ) :
    passageTime ν (target true 1) 0 (need 1) = Real.log 2 / ν ∧
    passageTime ν (target true 0) 0 (need 0) = Real.log 3 / ν := by
  norm_num [passageTime, target, need]

theorem pair_gaps (E : ℝ) :
    (need 1-E)*target false 0-(need 0+E)*target false 1 = 1/250-(2/5)*E ∧
    (need 0-E)*target true 1-(need 1+E)*target true 0 = 3/500-(39/100)*E := by
  norm_num [need, target]
  constructor <;> ring

theorem changed_margin {E : ℝ} (hE : E < 1/65) :
    0 < 3/500-(39/100)*E ∧
    (need 1+E)*target true 0 < (need 0-E)*target true 1 := by
  have h := (pair_gaps E).2
  constructor <;> nlinarith

theorem pair_margins {E : ℝ} (hE : E < 1/100) (changed : Bool) :
    (∀ i, E < need i) ∧ ∀ j, j ≠ winner changed →
      (need (winner changed)+E)*target changed j <
        (need j-E)*target changed (winner changed) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [need] <;> linarith
  · intro j hj
    cases changed <;> fin_cases j <;>
      norm_num [winner, need, target] at * <;> linarith

theorem exp_three : Real.exp (-3) ≤ 1/10 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 4
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The deadline is strictly beyond the raised-bar hit in both comparisons. -/
theorem deadlines {E : ℝ} (hE : E < 1/100) {ν : ℝ} (hν : 0 < ν)
    (changed : Bool) :
    need (winner changed)+E <
      referenceActivity ν (target changed (winner changed)) 0 (3/ν) := by
  have ht : -ν*(3/ν) = -3 := by field_simp
  have he := exp_three
  cases changed <;>
    simp only [winner, Bool.false_eq_true, ↓reduceIte, target, need,
      referenceActivity, ht] <;> norm_num at * <;> linarith

/-- One common monotone gain code and one common probability-code projection. -/
def amountRead (m : ℝ) : ℝ := m/(1+m)
def prospectRead : ℝ := 11/100
def meanAmount : ℝ := 1/10
def root : ℝ := 11/89
def scale : ℝ := 22/21
def baseline : ℝ := 89/1050
def localRead (m : ℝ) : ℝ := baseline + scale*amountRead m

theorem common_mean_requirements :
    (3/10 : ℝ) - (baseline + scale*prospectRead) = need 0 ∧
    (3/10 : ℝ) - localRead meanAmount = need 1 := by
  norm_num [baseline, scale, prospectRead, localRead, meanAmount, amountRead, need]

theorem root_data : amountRead root = prospectRead ∧ meanAmount < root ∧
    prospectRead = (11/50)*amountRead 1 := by
  norm_num [amountRead, root, prospectRead, meanAmount]

theorem amount_mono : StrictMonoOn amountRead (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  dsimp [amountRead]
  rw [div_lt_div_iff₀ (by linarith [ha] : 0 < 1+a) (by linarith [hb] : 0 < 1+b)]
  nlinarith

theorem amount_derivative {m : ℝ} (hm : 0 ≤ m) :
    HasDerivAt amountRead (1/(1+m)^2) m := by
  convert (hasDerivAt_id m).div ((hasDerivAt_const m (1:ℝ)).add (hasDerivAt_id m))
    (by linarith : 1+m ≠ 0) using 1
  · rfl
  · change 1/(1+m)^2 = (1*(1+m)-m*(0+1))/(1+m)^2
    congr 1
    ring

theorem amount_slope {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) :
    1/4 ≤ 1/(1+m)^2 := by
  rcases hm with ⟨hm0, hm1⟩
  rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1+m))]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1-m) (by linarith : 0 ≤ 3+m)]

def queryAmount (i : Fin 2) : ℝ := if i = 0 then 3/25 else 13/100

theorem price_bracket :
    amountRead (queryAmount 0) < prospectRead ∧
    prospectRead < amountRead (queryAmount 1) ∧
    queryAmount 1-queryAmount 0 = 1/100 ∧
    meanAmount < queryAmount 0 := by
  norm_num [amountRead, queryAmount, prospectRead, meanAmount]

/-- A uniform score error of 10⁻⁵ pays the complete inverse and grid error. -/
theorem strict_price_reserve :
    (2*(1/100000)/scale)/(1/4)+(1/100 : ℝ) < root-meanAmount := by
  norm_num [scale, root, meanAmount]

end
end MindFormal.CashDirect
