import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.A695LearningValue.PriceRows
noncomputable section
open Filter Topology
open scoped BigOperators

def mean {d : ℕ} (w : Fin d → ℝ) : ℝ := (∑ j, w j)/d
def equilibrium (d : ℕ) : ℝ := 9/(45+d)
def rate (d : ℕ) : ℝ := (45+d)/250

/-- Both writers at beta=.9 and common activity/presence=.2.
The mean and contrast modes are kept separately, for every entering row. -/
def active {d : ℕ} (w : Fin d → ℝ) (j : Fin d) (t : ℝ) : ℝ :=
  equilibrium d+(mean w-equilibrium d)*Real.exp (-rate d*t)+
    (w j-mean w)*Real.exp (-(9/50)*t)

theorem active_sum {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ) (t : ℝ) :
    (∑ j, active w j t) =
      d*(equilibrium d+(mean w-equilibrium d)*Real.exp (-rate d*t)) := by
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold active
  simp_rw [sub_mul]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold mean
  field_simp [hn]
  ring

theorem active_derivative {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    HasDerivAt (active w j)
      (9/250-(9/50)*active w j t-(1/250)*(∑ k, active w k t)) t := by
  have h := ((((hasDerivAt_id t).const_mul (-rate d)).exp.const_mul
    (mean w-equilibrium d)).const_add (equilibrium d)).add
      (((hasDerivAt_id t).const_mul (-(9/50):ℝ)).exp.const_mul (w j-mean w))
  convert h using 1
  · rfl
  · rw [active_sum hd]
    dsimp [active,equilibrium,rate]
    have hn : (45+(d:ℝ)) ≠ 0 := by positivity
    field_simp [hn]
    ring

def inactive {d : ℕ} (own j : Fin d) (t : ℝ) : ℝ :=
  (if j=own then 1/10 else 0)-1/(10*d)+
    (1/(10*d))*Real.exp (-(d/250)*t)

theorem inactive_sum {d : ℕ} (hd : 0 < d) (own : Fin d) (t : ℝ) :
    (∑ j, inactive own j t)=(1/10)*Real.exp (-(d/250)*t) := by
  classical
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [inactive,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  field_simp [hn]
  ring

theorem inactive_derivative {d : ℕ} (hd : 0 < d) (own j : Fin d) (t : ℝ) :
    HasDerivAt (inactive own j) (-(1/250)*(∑ k, inactive own k t)) t := by
  have h := (((hasDerivAt_id t).const_mul (-(d/250):ℝ)).exp.const_mul
    ((1:ℝ)/(10*d))).const_add ((if j=own then (1:ℝ)/10 else 0)-1/(10*d))
  convert h using 1
  · rfl
  · rw [inactive_sum hd]
    have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp [hn,id_eq]
    rfl

theorem active_initial {d : ℕ} (w : Fin d → ℝ) (j : Fin d) : active w j 0=w j := by
  simp [active]

theorem inactive_initial {d : ℕ} (own j : Fin d) :
    inactive own j 0=if j=own then 1/10 else 0 := by simp [inactive]

theorem active_limit {d : ℕ} (w : Fin d → ℝ) (j : Fin d) :
    Tendsto (active w j) atTop (𝓝 (equilibrium d)) := by
  have hr : 0 < rate d := by dsimp [rate]; positivity
  have h1 := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))
  have h2 := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(9/50:ℝ)<0))
  change Tendsto (fun t ↦ equilibrium d+(mean w-equilibrium d)*Real.exp (-rate d*t)+
    (w j-mean w)*Real.exp (-(9/50)*t)) atTop (𝓝 (equilibrium d))
  simpa only [Function.comp_apply,id_eq,mul_zero,add_zero] using
    (tendsto_const_nhds.add (h1.const_mul (mean w-equilibrium d))).add
      (h2.const_mul (w j-mean w))

theorem inactive_limit {d : ℕ} (hd : 0 < d) (own j : Fin d) :
    Tendsto (inactive own j) atTop
      (𝓝 ((if j=own then (1:ℝ)/10 else 0)-1/(10*d))) := by
  have hn : (0:ℝ)<d := by exact_mod_cast hd
  have hr : -(d/250:ℝ)<0 := neg_neg_of_pos (div_pos hn (by norm_num))
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)
  change Tendsto (fun t ↦ (if j=own then (1:ℝ)/10 else 0)-1/(10*d)+
    (1/(10*d))*Real.exp (-(d/250)*t)) atTop _
  simpa only [Function.comp_apply,id_eq,mul_zero,add_zero] using
    tendsto_const_nhds.add (h.const_mul ((1:ℝ)/(10*d)))

/-- Complete pools at the limiting row comparison. The floor plus
feature drive is .02; every positive active row and the fine row is counted. -/
theorem evaluated :
    equilibrium 2=9/47 ∧ equilibrium 3=3/16 ∧
    (1/10:ℝ)-1/(10*2)=1/20 ∧ (1/10:ℝ)-1/(10*3)=1/15 ∧
    ((1/20:ℝ)/5)/(1/50+2*((9/47)/5)+(1/20)/5)=47/501 ∧
    ((1/15:ℝ)/5)/(1/50+3*((3/16)/5)+(1/15)/5)=16/175 ∧
    ((3/16:ℝ)/5)/(1/50+3*((3/16)/5)+(1/15)/5)=9/35 ∧
    (47/501:ℝ)-37/400=263/200400 ∧
    (37/400:ℝ)-16/175=3/2800 ∧ (37/400:ℝ)<9/35 := by
  norm_num [equilibrium]

end
end MindFormal.A695LearningValue.PriceRows
