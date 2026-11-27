import MindFormal.Example.TaskPreparations.Pool
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The explicit comparison activities of 19.54--19.57. These are reference
functions, never declared to be means or noise-free admitted minds. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped BigOperators

def H (t : ℝ) := 1-Real.exp (-t)
def J (t : ℝ) := 1-(1+t)*Real.exp (-t)
def K (t : ℝ) := 1-(1+t+t^2/2)*Real.exp (-t)

theorem H_deriv (t : ℝ) : HasDerivAt H (Real.exp (-t)) t := by
  unfold H
  convert (((hasDerivAt_id t).neg.exp).const_sub 1) using 1 <;> simp

theorem J_deriv (t : ℝ) : HasDerivAt J (t*Real.exp (-t)) t := by
  unfold J
  convert ((((hasDerivAt_id t).const_add 1).mul (hasDerivAt_id t).neg.exp).const_sub 1)
    using 1 <;> simp ; ring

theorem K_deriv (t : ℝ) : HasDerivAt K ((t^2/2)*Real.exp (-t)) t := by
  unfold K
  convert (((((hasDerivAt_id t).const_add 1).add ((hasDerivAt_id t).pow 2 |>.div_const 2)).mul
    (hasDerivAt_id t).neg.exp).const_sub 1) using 1 <;> simp ; ring

theorem HKJ_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ K t ∧ K t ≤ J t ∧ J t ≤ H t ∧ H t ≤ 1 := by
  have hm : Monotone K := monotone_of_hasDerivAt_nonneg K_deriv (fun t ↦ by positivity)
  have hk : 0 ≤ K t := by simpa [K] using hm ht
  have he := Real.exp_pos (-t)
  refine ⟨hk, ?_, ?_, ?_⟩ <;> simp only [H, J, K] <;> nlinarith [sq_nonneg t]

theorem H_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ H t := by
  have h := HKJ_bounds ht
  linarith [h.1, h.2.1, h.2.2.1]

theorem J_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ J t :=
  (HKJ_bounds ht).1.trans (HKJ_bounds ht).2.1

/-- Core input with zero reference primary support; native primary input is
retained separately and paid for by `raw_error`. -/
def checkingCoreInput (χ : ℝ) : Fin 8 → ℝ := ![11,100*χ+1,1,3,7,67-100*χ,0,0]

def checkingRef (strength χ t : ℝ) : Fin 8 → ℝ :=
  ![1/10,χ*H t,strength*χ*J t,22/100*H t-strength*χ*K t,
    6/100*H t+strength*χ*K t,1/5*Real.exp (-t)+(46/100-χ)*H t-strength*χ*J t,0,0]

def designCoreInput (f g : ℝ) : Fin 10 → ℝ :=
  ![11,100*f+1,100*g+1,1,3,4,7,62-100*(f+g),0,0]

def designRef (f g t : ℝ) : Fin 10 → ℝ :=
  ![1/10,f*H t,g*H t,3/4*(f+g)*J t,22/100*H t-3/4*(f+g)*K t,
    3/100*H t,6/100*H t+3/4*(f+g)*K t,
    1/5*Real.exp (-t)+(41/100-f-g)*H t-3/4*(f+g)*J t,0,0]

def detectionCoreInput (μ : ℝ) : Fin 6 → ℝ := ![100*μ+1,16,6,67-100*μ,0,0]

def detectionRef (strength μ t : ℝ) : Fin 6 → ℝ :=
  ![μ*H t,15/100*H t-strength*μ*J t,5/100*H t+strength*μ*J t,
    1/2*Real.exp (-t)+(66/100-μ)*H t,0,0]

def learnerCoreInput : Fin 5 → ℝ := ![31,16,43,0,0]
def learnerRef (t : ℝ) : Fin 5 → ℝ :=
  ![30/100*H t,15/100+75/100*Real.exp (-t),42/100-22/100*Real.exp (-t),0,0]

def learnerValueRef (speed t : ℝ) (i : Fin 5) (b : Fin 2) : ℝ :=
  if i = 1 then if b = 0 then 1-Real.exp (-2*speed*t)
    else 1/10*(1-Real.exp (-speed*t)) else if i = 0 ∧ b = 0 then 9/20 else 0

theorem checking_input_sum (χ : ℝ) : ∑ i, checkingCoreInput χ i = 90 := by
  simp [checkingCoreInput, Fin.sum_univ_succ]
  ring

theorem design_input_sum (f g : ℝ) : ∑ i, designCoreInput f g i = 90 := by
  simp [designCoreInput, Fin.sum_univ_succ]
  ring

theorem detection_input_sum (μ : ℝ) : ∑ i, detectionCoreInput μ i = 90 := by
  simp [detectionCoreInput, Fin.sum_univ_succ]
  ring

theorem learner_input_sum : ∑ i, learnerCoreInput i = 90 := by
  norm_num [learnerCoreInput, Fin.sum_univ_succ]

theorem checking_columns (strength : ℚ) (j : Fin 8) :
    ∑ i, (checkingLinks strength i j : ℝ) = 0 := by
  fin_cases j <;> norm_num [checkingLinks, Fin.sum_univ_succ]

theorem design_columns (j : Fin 10) : ∑ i, (designLinks i j : ℝ) = 0 := by
  fin_cases j <;> norm_num [designLinks, Fin.sum_univ_succ]

theorem detection_columns (strength : ℚ) (j : Fin 6) :
    ∑ i, (detectionLinks strength i j : ℝ) = 0 := by
  fin_cases j <;> norm_num [detectionLinks, Fin.sum_univ_succ]

theorem checking_rows (strength : ℚ) (hs : |(strength : ℝ)| ≤ 3 / 2) (i : Fin 8) :
    ∑ j, |(checkingLinks strength i j : ℝ)| ≤ 350 := by
  fin_cases i <;> norm_num [checkingLinks, Fin.sum_univ_succ, abs_mul] <;>
    linarith [abs_nonneg (strength : ℝ)]

theorem design_rows (i : Fin 10) : ∑ j, |(designLinks i j : ℝ)| ≤ 350 := by
  fin_cases i <;> norm_num [designLinks, Fin.sum_univ_succ]

theorem detection_rows (strength : ℚ) (hs : |(strength : ℝ)| ≤ 1) (i : Fin 6) :
    ∑ j, |(detectionLinks strength i j : ℝ)| ≤ 350 := by
  fin_cases i <;> norm_num [detectionLinks, Fin.sum_univ_succ, abs_mul] <;>
    linarith [abs_nonneg (strength : ℝ)]

end
end MindFormal.TaskPreparations
