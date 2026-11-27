import MindFormal.Chapters.Ch20.OmissionTests.L84.NativeExposure

set_option linter.style.header false

/-! Computed bounds and native guard margins of the fixed exposure.
Only positive primitive rates and focus gain are parameters. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def examLink (t : ℝ) : ℝ :=
  exposureLink (exposureRate 100000 exposureBeta exposureLevel) 10000 t

def examSelf (t : ℝ) : ℝ :=
  exposureSelf (selfRate 100000 exposureBeta exposureLevel)
    (exposureRate 100000 exposureBeta exposureLevel)
    (selfConstant 100000 exposureBeta exposureLevel (exposureScale (1/10) exposureLevel)
      100 (1/100000))
    (selfCoupling 100000 exposureBeta exposureLevel (exposureScale (1/10) exposureLevel))
    10000 exposureLevel t

def examState (t : ℝ) : MindState (Fin 6) 1 Unit Unit :=
  exposureState exposureLevel (examLink t) (examSelf t) 4000

def examInput (t : ℝ) : Fin 6 → ℝ :=
  exposureInput (1/10) exposureLevel 100 (1/100000) (examLink t) (examSelf t)

theorem exam_link_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < examLink t ∧ examLink t ≤ 10000 := by
  have he : Real.exp (-exposureRate 100000 exposureBeta exposureLevel*t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hk : 0 < exposureRate 100000 exposureBeta exposureLevel := by
      norm_num [exposureRate, exposureBeta, exposureLevel]
    nlinarith
  constructor
  · exact mul_pos (by norm_num) (Real.exp_pos _)
  · dsimp [examLink, exposureLink]
    nlinarith

theorem exam_self_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ examSelf t ∧ examSelf t < 3 := by
  refine ⟨?_, concrete_self_bound ht⟩
  apply exposureSelf_nonneg <;>
    norm_num [selfRate, exposureRate, selfConstant, selfCoupling, exposureScale,
      exposureBeta, exposureLevel]
  exact ht

/-- The known-question drive has room to pay any focus gain at most one. -/
theorem exam_input_lower {t : ℝ} (ht : 0 ≤ t) : 1897 ≤ examInput t 2 := by
  obtain ⟨hw, _⟩ := exam_link_bounds ht
  obtain ⟨_, hW⟩ := exam_self_bounds ht
  norm_num [examInput, exposureInput, exposureScale, exposureLevel] at ⊢
  nlinarith

theorem exam_input_nonnegative {t : ℝ} (ht : 0 ≤ t) : 0 ≤ examInput t := by
  intro i
  change 0 ≤ examInput t i
  by_cases hi : i = 2
  · subst i
    linarith [exam_input_lower ht]
  · simp [examInput, exposureInput, hi]

theorem exam_input_bound {t : ℝ} (ht : 0 ≤ t) : ‖examInput t‖ ≤ 200000 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 200000)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (exam_input_nonnegative ht i)]
  by_cases hi : i = 2
  · subst i
    obtain ⟨_, hw⟩ := exam_link_bounds ht
    obtain ⟨hW, _⟩ := exam_self_bounds ht
    norm_num [examInput, exposureInput, exposureScale, exposureLevel]
    nlinarith
  · simp [examInput, exposureInput, hi]

theorem exam_input_continuous : Continuous examInput := by
  unfold examInput exposureInput examLink examSelf exposureLink exposureSelf twoRateKernel
  apply continuous_pi
  intro i
  split_ifs <;> fun_prop

theorem concrete_reference_path {ν lam focus : ℚ}
    (hν : 0 < ν) (hlam : 0 < lam) (hf : 0 < focus)
    (noise : ℝ) (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    (concreteExposureReference hν hlam hf noise H).path t = examState t := by
  norm_num [concreteExposureReference, exposureReference, exposureData, omissionData,
    RationalMind.toInstance, EquationInstance.drift, examState, examLink, examSelf,
    exposurePath, exposureBeta]

theorem concrete_reference_input {ν lam focus : ℚ}
    (hν : 0 < ν) (hlam : 0 < lam) (hf : 0 < focus)
    (noise : ℝ) (H : ℝ≥0) (t : ℝ) :
    (concreteExposureReference hν hlam hf noise H).input t = examInput t := by
  change exposureInput (1/10) exposureLevel 100 (1/100000)
    (exposureLink (exposureRate 100000 (↑(99999/100000:ℚ)) exposureLevel) 10000 t)
    (exposureSelf (selfRate 100000 (↑(99999/100000:ℚ)) exposureLevel)
      (exposureRate 100000 (↑(99999/100000:ℚ)) exposureLevel)
      (selfConstant 100000 (↑(99999/100000:ℚ)) exposureLevel
        (exposureScale (1/10) exposureLevel) 100 (1/100000))
      (selfCoupling 100000 (↑(99999/100000:ℚ)) exposureLevel
        (exposureScale (1/10) exposureLevel)) 10000 exposureLevel t) = _
  norm_num [examInput, examLink, examSelf, exposureBeta]

/-- The actual source has both a strict qualification margin and strict
exclusion of every other content throughout its exposure reference. -/
theorem exam_focus_margins (s : PhysicalState 6 1 Unit Unit) (t : ℝ)
    (hclose : ‖s.val - examState t‖ ≤ 1 / 1000) (i : Fin 6) :
    (0 ≤ min (mindActivity s.val i) (mindActivity s.val i-1/2) ↔
      some (2:Fin 6) = some i) := by
  have h := (norm_le_pi_norm (s.val-examState t) (.inr (.inl i))).trans hclose
  change |mindActivity s.val i-(if i = 2 then exposureLevel else 0)| ≤ 1/1000 at h
  by_cases hi : i = 2
  · subst i
    simp only [ite_true, exposureLevel] at h
    constructor
    · intro _
      rfl
    · intro _
      exact le_min (by linarith [(abs_le.mp h).1]) (by linarith [(abs_le.mp h).1])
  · simp only [hi, ite_false, sub_zero] at h
    constructor
    · intro hm
      have hh := (le_min_iff.mp hm).2
      linarith [(abs_le.mp h).2]
    · intro he
      exact False.elim (hi (Option.some.inj he).symm)

end
end MindFormal.OmissionTests.L84
