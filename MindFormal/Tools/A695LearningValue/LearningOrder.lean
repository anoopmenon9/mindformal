import MindFormal.Tools.A695LearningValue.LearningPhases

set_option linter.style.header false

namespace MindFormal.A695LearningValue.LearningKernels
noncomputable section
open Set A595Carried.OmissionLeading

def singleX (t : ℝ) : ℝ := flowX (1/2) 0 t
def singleR (t : ℝ) : ℝ := flowR (1/2) 0 0 t
def bindingTail (xi xj rj : ℝ) : ℝ := xi*rj/4+xi*xj/8

def cueFirst (l1 l2 : ℝ) : ℝ :=
  phaseDose (1/2) 1 (1/2) 0 0 (singleX l1) (singleR l1) l2+
    bindingTail (singleX l2) (flowX 0 (singleX l1) l2)
      (flowR 0 (singleX l1) (singleR l1) l2)

def targetFirst (l1 l2 : ℝ) : ℝ :=
  phaseDose (1/2) 0 0 (1/2) (singleX l2) 0 0 l1+
    bindingTail (flowX 0 (singleX l2) l1) (singleX l1) (singleR l1)

def orderContrast (l1 l2 : ℝ) : ℝ := Z1 l1*Z0 l2+Z0 l1*Z1 l2

theorem exp_double (t : ℝ) : Real.exp (-(2*t))=(Real.exp (-t))^2 := by
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

theorem targetFirst_eq (l1 l2 : ℝ) : targetFirst l1 l2=Z0 l1*Z0 l2/32 := by
  unfold targetFirst bindingTail singleX singleR flowX flowR phaseDose Z0 Z1
  rw [exp_double]
  ring

theorem cueFirst_eq (l1 l2 : ℝ) :
    cueFirst l1 l2=Z0 l1*Z0 l2/32+5*orderContrast l1 l2/16 := by
  unfold cueFirst bindingTail singleX singleR flowX flowR phaseDose orderContrast Z0 Z1
  rw [exp_double]
  ring

theorem order_coefficient_difference (l1 l2 : ℝ) :
    cueFirst l1 l2-targetFirst l1 l2=5*orderContrast l1 l2/16 := by
  rw [cueFirst_eq,targetFirst_eq]
  ring

theorem Z0_pos {t : ℝ} (ht : 0 < t) : 0 < Z0 t := by
  unfold Z0
  have hh := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  linarith

theorem Z1_pos {t : ℝ} (ht : 0 < t) : 0 < Z1 t := by
  have he := Real.add_one_lt_exp ht.ne'
  have hp := mul_pos (sub_pos.mpr he) (Real.exp_pos (-t))
  rw [sub_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero] at hp
  simpa only [Z1,add_comm t 1] using hp

theorem orderContrast_pos {l1 l2 : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) :
    0 < orderContrast l1 l2 :=
  add_pos (mul_pos (Z1_pos h1) (Z0_pos h2)) (mul_pos (Z0_pos h1) (Z1_pos h2))

theorem order_coefficient_strict {l1 l2 : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) :
    targetFirst l1 l2 < cueFirst l1 l2 := by
  have hh := orderContrast_pos h1 h2
  rw [cueFirst_eq,targetFirst_eq]
  linarith

end
end MindFormal.A695LearningValue.LearningKernels
