import MindFormal.Chapters.Ch20.OmissionTests.L84.MaskedReference
import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureFacts

set_option linter.style.header false

/-! Fixed finite parameters for the common instruction. Its positive
peak and finite fast decay are primitive parameters; the complete learned
row bounds and nonnegative continuation input are derived below. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators NNReal

def maskPeak : ℝ := 10^12
def maskRate : ℝ := 10^30
def maskedQuestion (t : ℝ) : ℝ := maskInstruction maskPeak maskRate t
def maskedSilent (t : ℝ) : ℝ :=
  maskSilentLink 100000 exposureBeta exposureLevel maskPeak maskRate t
def maskedExtra (t : ℝ) : ℝ :=
  maskSelfExtra 100000 exposureBeta (1/10) exposureLevel maskPeak maskRate t
def maskedSelf (t : ℝ) : ℝ := examSelf t + maskedExtra t
def maskedExamState (t : ℝ) : MindState (Fin 6) 1 Unit Unit :=
  maskedState exposureLevel (examLink t) (maskedSelf t) 4000 (maskedSilent t)
def maskedExamInput (t : ℝ) : Fin 6 → ℝ :=
  maskedInput (1/10) exposureLevel 100 (1/100000)
    (examLink t) (maskedSelf t) (maskedQuestion t) (maskedSilent t)

theorem masked_question_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 < maskedQuestion t ∧ maskedQuestion t ≤ maskPeak := by
  have he : Real.exp (-maskRate * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by dsimp [maskRate]; nlinarith)
  constructor
  · exact mul_pos (by norm_num [maskPeak]) (Real.exp_pos _)
  · exact (mul_le_mul_of_nonneg_left he (by norm_num [maskPeak])).trans_eq (mul_one _)

theorem masked_silent_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ maskedSilent t ∧ maskedSilent t < 1/1000000 := by
  constructor
  · apply maskSilentLink_nonneg <;>
      norm_num [exposureBeta,exposureLevel,maskPeak,maskRate,exposureRate]
    exact ht
  · have hb := maskSilentLink_bound
      (m := 100000) (β := exposureBeta) (a := exposureLevel)
      (B := maskPeak) (v := maskRate)
      (by norm_num) (by norm_num [exposureBeta]) (by norm_num [exposureLevel])
      (by norm_num [maskPeak])
      (by norm_num [exposureRate,exposureBeta,exposureLevel])
      (by norm_num [exposureRate,exposureBeta,exposureLevel,maskRate]) ht
    apply lt_of_le_of_lt hb
    norm_num [exposureBeta,exposureLevel,exposureRate,maskPeak,maskRate]

theorem masked_extra_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ maskedExtra t ∧ maskedExtra t < 1/1000000 := by
  constructor
  · apply maskSelfExtra_nonneg <;>
      norm_num [exposureBeta,exposureLevel,maskPeak,maskRate,exposureRate,selfRate]
    exact ht
  · have hb := maskSelfExtra_bound
      (m := 100000) (β := exposureBeta) (g := 1/10) (a := exposureLevel)
      (B := maskPeak) (v := maskRate)
      (by norm_num) (by norm_num [exposureBeta]) (by norm_num) (by norm_num [exposureLevel])
      (by norm_num [maskPeak]) (by norm_num [exposureLevel])
      (by norm_num [exposureRate,exposureBeta,exposureLevel])
      (by norm_num [selfRate,exposureBeta,exposureLevel])
      (by norm_num [selfRate,exposureRate,exposureBeta,exposureLevel])
      (by norm_num [selfRate,exposureBeta,exposureLevel,maskRate])
      (by norm_num [exposureRate,exposureBeta,exposureLevel,maskRate]) ht
    apply lt_of_le_of_lt hb
    norm_num [maskSelfCoefficient,exposureScale,exposureBeta,exposureLevel,
      exposureRate,selfRate,maskPeak,maskRate]

theorem masked_self_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ maskedSelf t ∧ maskedSelf t < 4 := by
  obtain ⟨h0,h1⟩ := exam_self_bounds ht
  obtain ⟨h2,h3⟩ := masked_extra_bounds ht
  dsimp [maskedSelf]
  constructor <;> linarith

theorem masked_input_lower {t : ℝ} (ht : 0 ≤ t) :
    1896 ≤ maskedExamInput t 2 := by
  have hbase := exam_input_lower ht
  have hQ := (masked_question_bounds ht).1
  have hz := (masked_silent_bounds ht).1
  have hd := (masked_extra_bounds ht).2
  norm_num [maskedExamInput,maskedInput,maskedSelf,exposureScale,exposureLevel,
    examInput,exposureInput] at * 
  nlinarith

theorem masked_input_nonnegative {t : ℝ} (ht : 0 ≤ t) : 0 ≤ maskedExamInput t := by
  intro i
  change 0 ≤ maskedExamInput t i
  by_cases hc : i = 2
  · subst i
    linarith [masked_input_lower ht]
  · by_cases hq : i = 4
    · subst i
      exact (masked_question_bounds ht).1.le
    · simp [maskedExamInput,maskedInput,hc,hq]

theorem masked_input_bound {t : ℝ} (ht : 0 ≤ t) :
    ‖maskedExamInput t‖ ≤ 20 * maskPeak + 200000 := by
  have hP : 0 ≤ maskPeak := by norm_num [maskPeak]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 20 * maskPeak + 200000)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (masked_input_nonnegative ht i)]
  by_cases hc : i = 2
  · subst i
    have hw := (exam_link_bounds ht).2
    have hW := (masked_self_bounds ht).1
    have hQ := (masked_question_bounds ht).2
    have hz := (masked_silent_bounds ht).2
    norm_num [maskedExamInput,maskedInput,exposureScale,exposureLevel]
    nlinarith
  · by_cases hq : i = 4
    · subst i
      change maskedQuestion t ≤ _
      linarith [(masked_question_bounds ht).2]
    · simp only [maskedExamInput,maskedInput,hc,hq,ite_false]
      positivity

theorem masked_input_continuous : Continuous maskedExamInput := by
  unfold maskedExamInput maskedInput examLink exposureLink maskedSelf examSelf exposureSelf
    maskedExtra maskSelfExtra maskedQuestion maskInstruction maskedSilent maskSilentLink
    maskTripleKernel twoRateKernel
  apply continuous_pi
  intro i
  split_ifs <;> fun_prop

end
end MindFormal.OmissionTests.L84
