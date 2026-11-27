import MindFormal.Chapters.Ch20.OmissionTests.L84.MaskedCase

set_option linter.style.header false

/-! The particular masked reference has only primitive positive rate,
focus and noise arguments. Its learning equation and input budget are
constructed from the closed rows rather than supplied. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators NNReal

def concreteMaskedReference {ν lam focus : ℚ}
    (hν : 0 < ν) (hlam : 0 < lam) (hf : 0 < focus)
    (noise : ℝ) (H : ℝ≥0) :
    LearningReference
      ((exposureData ν lam focus).toInstance
        (exposureData_admissible hν hlam hf) noise).drift H := by
  let D := exposureData ν lam focus
  let hD := exposureData_admissible hν hlam hf
  let d := (D.toInstance hD noise).drift
  have hβ : d.β = exposureBeta := by
    norm_num [d,D,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift,exposureBeta]
  apply maskedReference d H 100000 exposureLevel 100 (1/10) (1/100000)
    10000 exposureLevel 4000 maskPeak maskRate
  · norm_num
  · rw [hβ]
    norm_num [exposureBeta]
  · rw [hβ]
    norm_num [exposureBeta]
  · norm_num [exposureLevel]
  · norm_num
  · norm_num
  · norm_num
  · norm_num [maskPeak]
  · rw [hβ]
    norm_num [exposureRate,exposureBeta,exposureLevel,maskRate]
  · rw [hβ]
    norm_num [selfRate,exposureBeta,exposureLevel,maskRate]
  · norm_num [exposureLevel]
  · norm_num [exposureLevel]
  · rfl
  · norm_num [d,D,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · intro q
    rfl
  · intro u
    simp [d,D,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · intro q
    norm_num [d,D,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · intro q
    norm_num [d,D,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · intro q
    simp [d,D,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · intro u hu
    ext b
    simp only [d,D,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift,Rat.cast_one,one_mul,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have he : (i : Fin 6) = 5 := Finset.mem_singleton.mp i.property
    rw [he,hu]
  · ext b
    simp [d,D,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · intro t ht
    rw [hβ]
    change maskedSelf t * exposureLevel + (1/100000) * exposureLevel ≤
      exposureScale (1/10) exposureLevel *
        (100 + examLink t * exposureLevel + maskedQuestion t + maskedSilent t * exposureLevel)
    have h := masked_input_lower ht.1
    norm_num [maskedExamInput,maskedInput] at h
    linarith

theorem concrete_masked_path {ν lam focus : ℚ}
    (hν : 0 < ν) (hlam : 0 < lam) (hf : 0 < focus)
    (noise : ℝ) (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    (concreteMaskedReference hν hlam hf noise H).path t = maskedExamState t := by
  norm_num [concreteMaskedReference,maskedReference,exposureData,omissionData,
    RationalMind.toInstance,EquationInstance.drift,maskedExamState,examLink,
    maskedSelf,examSelf,maskedExtra,maskedSilent,maskedPath,exposureBeta]

theorem concrete_masked_input {ν lam focus : ℚ}
    (hν : 0 < ν) (hlam : 0 < lam) (hf : 0 < focus)
    (noise : ℝ) (H : ℝ≥0) (t : ℝ) :
    (concreteMaskedReference hν hlam hf noise H).input t = maskedExamInput t := by
  dsimp only [concreteMaskedReference,maskedReference,RationalMind.toInstance,
    EquationInstance.drift,exposureData,omissionData]
  norm_num [maskedExamInput,examLink,maskedSelf,examSelf,maskedExtra,
    maskedQuestion,maskedSilent,exposureBeta]

theorem concrete_masked_start {ν lam focus : ℚ}
    (hν : 0 < ν) (hlam : 0 < lam) (hf : 0 < focus) (noise : ℝ) (H : ℝ≥0) :
    (concreteMaskedReference hν hlam hf noise H).start.val =
      exposureState exposureLevel 10000 exposureLevel 4000 := by
  rw [← learningReference_initial (concreteMaskedReference hν hlam hf noise H),
    concrete_masked_path]
  change maskedPath 100000 exposureBeta (1/10) exposureLevel 100 (1/100000)
    10000 exposureLevel 4000 maskPeak maskRate 0 = _
  exact maskedPath_zero _ _ _ _ _ _ _ _ _ _ _

end
end MindFormal.OmissionTests.L84
