import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureReference

set_option linter.style.header false

/-! A positive-writer admitted family realizing the exposure reference.
Only this examination phase is constructed here. No paired native
omission-and-test nonemptiness result is asserted. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators NNReal

def exposureBeta : ℝ := 99999 / 100000
def exposureLevel : ℝ := 17 / 20

def exposureData (ν lam focus : ℚ) : RationalMind 6 1 Unit Unit Unit :=
  omissionData ν lam 100 (1/10) (99999/100000) 100000 1 focus
    0 (1/2) (1/10) 1 1 (1/1000000) (1/100000)

theorem exposureData_admissible {ν lam focus : ℚ}
    (hν : 0 < ν) (hlam : 0 < lam) (hf : 0 < focus) :
    (exposureData ν lam focus).Admissible := by
  apply omissionData_admissible <;> norm_num <;> assumption

/-- The source's self-link remains uniformly small for all finite
examination durations, despite its moving full-II equation. -/
theorem concrete_self_bound {t : ℝ} (ht : 0 ≤ t) :
    exposureSelf (selfRate 100000 exposureBeta exposureLevel)
      (exposureRate 100000 exposureBeta exposureLevel)
      (selfConstant 100000 exposureBeta exposureLevel (exposureScale (1/10) exposureLevel)
        100 (1/100000))
      (selfCoupling 100000 exposureBeta exposureLevel (exposureScale (1/10) exposureLevel))
      10000 exposureLevel t < 3 := by
  have h := exposureSelf_upper
    (A := selfRate 100000 exposureBeta exposureLevel)
    (k := exposureRate 100000 exposureBeta exposureLevel)
    (F := selfConstant 100000 exposureBeta exposureLevel (exposureScale (1/10) exposureLevel)
      100 (1/100000))
    (G := selfCoupling 100000 exposureBeta exposureLevel (exposureScale (1/10) exposureLevel))
    (w0 := 10000) (W0 := exposureLevel)
    (by norm_num [selfRate, exposureBeta, exposureLevel])
    (by norm_num [exposureRate, exposureBeta, exposureLevel])
    (by norm_num [selfRate, exposureRate, exposureBeta, exposureLevel])
    (by norm_num [selfCoupling, exposureRate, exposureScale, exposureBeta, exposureLevel])
    (by norm_num) ht
  norm_num [selfRate, exposureRate, selfConstant, selfCoupling, exposureScale,
    exposureBeta, exposureLevel] at h ⊢
  linarith

/-- The displayed known-question presentation is genuinely nonnegative;
its compensation is not an illicit negative input or a response delivery. -/
theorem concrete_input_budget {t : ℝ} (ht : 0 ≤ t) :
    exposureSelf (selfRate 100000 exposureBeta exposureLevel)
        (exposureRate 100000 exposureBeta exposureLevel)
        (selfConstant 100000 exposureBeta exposureLevel (exposureScale (1/10) exposureLevel)
          100 (1/100000))
        (selfCoupling 100000 exposureBeta exposureLevel (exposureScale (1/10) exposureLevel))
        10000 exposureLevel t * exposureLevel + (1/100000) * exposureLevel ≤
      exposureScale (1/10) exposureLevel *
        (100 + exposureLink (exposureRate 100000 exposureBeta exposureLevel)
          10000 t * exposureLevel) := by
  have hW := concrete_self_bound ht
  have hw : 0 ≤ exposureLink (exposureRate 100000 exposureBeta exposureLevel) 10000 t := by
    unfold exposureLink
    positivity
  norm_num [exposureScale, exposureLevel] at hW hw ⊢
  nlinarith

def concreteExposureReference {ν lam focus : ℚ}
    (hν : 0 < ν) (hlam : 0 < lam) (hf : 0 < focus)
    (noise : ℝ) (H : ℝ≥0) :
    LearningReference
      ((exposureData ν lam focus).toInstance
        (exposureData_admissible hν hlam hf) noise).drift H := by
  let D := exposureData ν lam focus
  let hD := exposureData_admissible hν hlam hf
  let d := (D.toInstance hD noise).drift
  have hβ : d.β = exposureBeta := by
    norm_num [d, D, exposureData, omissionData, RationalMind.toInstance,
      EquationInstance.drift, exposureBeta]
  apply exposureReference d H 100000 exposureLevel 100 (1/10) (1/100000)
    10000 exposureLevel 4000
  · norm_num
  · rw [hβ]
    norm_num [exposureBeta]
  · rw [hβ]
    norm_num [exposureBeta]
  · norm_num [exposureLevel]
  · norm_num
  · norm_num
  · norm_num
  · norm_num [exposureLevel]
  · norm_num [exposureLevel]
  · rfl
  · norm_num [d, D, exposureData, omissionData, RationalMind.toInstance, EquationInstance.drift]
  · intro z
    rfl
  · intro u
    simp [d, D, exposureData, omissionData, RationalMind.toInstance, EquationInstance.drift]
  · intro r
    norm_num [d, D, exposureData, omissionData, RationalMind.toInstance, EquationInstance.drift]
  · intro r
    norm_num [d, D, exposureData, omissionData, RationalMind.toInstance, EquationInstance.drift]
  · intro z
    simp [d, D, exposureData, omissionData, RationalMind.toInstance, EquationInstance.drift]
  · intro u hu
    ext b
    simp only [d, D, exposureData, omissionData, RationalMind.toInstance,
      EquationInstance.drift, Rat.cast_one, one_mul, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have he : (i : Fin 6) = 5 := Finset.mem_singleton.mp i.property
    rw [he, hu]
  · ext b
    simp [d, D, exposureData, omissionData, RationalMind.toInstance, EquationInstance.drift]
  · intro t ht
    rw [hβ]
    exact concrete_input_budget ht.1

end
end MindFormal.OmissionTests.L84
