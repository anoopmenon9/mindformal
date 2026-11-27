import MindFormal.Example.A695LearningValue.LearningOrderPhases
import MindFormal.Example.A695LearningValue.LearningLong

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission LearningKernels
open scoped NNReal

def lessonError (P : Parameters) (a d : ℝ) : ℝ :=
  P.m^2*uniformConstant 2 a+P.m*(d+2)*Real.exp (-2*d)

/-- The long blank retains the complete coefficient, with a bound uniform
in its duration. Both writers and the carried traces remain in the reference. -/
theorem lesson_native_error (P : Parameters) (k l : Fin 2)
    {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (H : ℝ≥0) (htime : (H : ℝ) = a + b + d)
    (hsmall : 3 * (4 * P.m * H) ≤ 1) (hhalf : 2 * (4 * P.m * H) ≤ 1 / 2)
    (hfinal : 2 * (P.m * (4 * (a + b) + 4)) ≤ 1 / 2) (i j : Fin 2) :
    |mindRelation ((reference P (lessonDisplay k l a b)).state H) i j-
      P.m*fullCoefficient P (lessonDisplay k l a b) i j (a+b)| ≤
      lessonError P (a+b) d := by
  let D := lessonDisplay k l a b
  have hab : 0 < a+b := add_pos ha hb
  have habH : a+b ≤ H := by linarith
  have hu : ∀ s ∈ Ioc (a+b) (H : ℝ),D.input s=0 :=
    fun _ hs ↦ lesson_blank k l hb.le hs.1
  have hu' : ∀ s ∈ Ioo (a+b) (a+b+d),D.input s=0 :=
    fun _ hs ↦ lesson_blank k l hb.le hs.1
  have he := long_blank_error P D H hab habH
    (by simpa only [Nat.cast_ofNat,show (2 : ℝ)+1=3 by norm_num] using hsmall)
    (by simpa using hhalf) (by simpa using hfinal) hu i j
  have ht := full_tail_bound P D hab.le hd hu' i j
  have hc : fullCoefficient P D i j H=fullCoefficient P D i j (a+b) := by
    rw [htime]
    exact fullCoefficient_blank P D hab.le hd hu' i j
  have ht' : |coefficient P D i j H-fullCoefficient P D i j (a+b)| ≤
      (d+2)*Real.exp (-2*d) := by
    rw [← hc,htime]
    exact (abs_sub_comm _ _).le.trans ht
  have hm : |P.m*coefficient P D i j H-P.m*fullCoefficient P D i j (a+b)| ≤
      P.m*((d+2)*Real.exp (-2*d)) := by
    rw [← mul_sub,abs_mul,abs_of_pos P.m_pos]
    exact mul_le_mul_of_nonneg_left ht' P.m_pos.le
  simpa only [lessonError,mul_assoc] using
    (abs_sub_le _ (P.m*coefficient P D i j H) _).trans (add_le_add he hm)

theorem cue_first_native_error (P : Parameters) (hβ : P.β = 1 / 2)
    {l1 l2 d : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hd : 0 ≤ d)
    (H : ℝ≥0) (htime : (H : ℝ) = l1 + l2 + d)
    (hsmall : 3 * (4 * P.m * H) ≤ 1) (hhalf : 2 * (4 * P.m * H) ≤ 1 / 2)
    (hfinal : 2 * (P.m * (4 * (l1 + l2) + 4)) ≤ 1 / 2) :
    |mindRelation ((reference P (lessonDisplay 0 1 l1 l2)).state H) 1 0-
      P.m*cueFirst l1 l2| ≤ lessonError P (l1+l2) d := by
  simpa only [cue_first_coefficient P hβ h1.le h2.le] using
    lesson_native_error P 0 1 h1 h2 hd H htime hsmall hhalf hfinal 1 0

theorem target_first_native_error (P : Parameters) (hβ : P.β = 1 / 2)
    {l1 l2 d : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hd : 0 ≤ d)
    (H : ℝ≥0) (htime : (H : ℝ) = l1 + l2 + d)
    (hsmall : 3 * (4 * P.m * H) ≤ 1) (hhalf : 2 * (4 * P.m * H) ≤ 1 / 2)
    (hfinal : 2 * (P.m * (4 * (l1 + l2) + 4)) ≤ 1 / 2) :
    |mindRelation ((reference P (lessonDisplay 1 0 l2 l1)).state H) 1 0-
      P.m*targetFirst l1 l2| ≤ lessonError P (l1+l2) d := by
  have he := lesson_native_error P 1 0 h2 h1 hd H (by linarith) hsmall hhalf
    (by simpa only [add_comm l2 l1] using hfinal) 1 0
  rw [target_first_coefficient P hβ h1.le h2.le] at he
  simpa only [add_comm l2 l1] using he

end
end MindFormal.A695LearningValue.LearningLeading
