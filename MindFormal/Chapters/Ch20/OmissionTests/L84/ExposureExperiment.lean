import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureFacts
import MindFormal.Run.ChapterBundles

set_option linter.style.header false

/-! An admitted positive-noise exposure with a predetermined known input.
The event proving its native focus is constructed separately. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)

def exposureInstance (noise : ℝ) : EquationInstance 6 1 Unit Unit Unit :=
  (exposureData ν lam 1).toInstance (exposureData_admissible hν hlam (by norm_num)) noise

theorem exposure_admission {noise : ℝ} (hn : 0 < noise) :
    InstanceAdmission (exposureInstance hν hlam noise) :=
  (exposureData ν lam 1).admission (exposureData_admissible hν hlam (by norm_num)) hn

def exposureHeldReference (noise : ℝ) (H : ℝ≥0) :
    LearningReference (exposureInstance hν hlam noise).drift H :=
  nativeExposureReference hν hlam (by norm_num) noise
    (concreteExposureReference hν hlam (by norm_num) noise H) rfl
    (fun t ht ↦ by rw [concrete_reference_input]; norm_num; linarith [exam_input_lower ht.1])

theorem exposureHeld_path (noise : ℝ) (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    (exposureHeldReference hν hlam noise H).path t = examState t :=
  concrete_reference_path hν hlam (by norm_num) noise H t

def exposureKnownInput (t : ℝ) : Fin 6 → ℝ := focusPaidInput 1 (examInput t)

theorem exposureHeld_input (noise : ℝ) (H : ℝ≥0) (t : ℝ) :
    (exposureHeldReference hν hlam noise H).input t = exposureKnownInput t := by
  change focusPaidInput (↑(1:ℚ))
    ((concreteExposureReference hν hlam (by norm_num) noise H).input t) = _
  rw [concrete_reference_input]
  norm_num [exposureKnownInput]

theorem exposure_known_input_nonnegative {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ exposureKnownInput t := by
  intro i
  change 0 ≤ exposureKnownInput t i
  unfold exposureKnownInput focusPaidInput
  by_cases hi : i = 2
  · subst i
    simp only [ite_true]
    linarith [exam_input_lower ht]
  · simp only [hi, ite_false, sub_zero]
    exact exam_input_nonnegative ht i

theorem exposure_known_input_bound {t : ℝ} (ht : 0 ≤ t) :
    ‖exposureKnownInput t‖ ≤ 200000 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 200000)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (exposure_known_input_nonnegative ht i)]
  have hc := norm_le_pi_norm (examInput t) i
  rw [Real.norm_eq_abs, abs_of_nonneg (exam_input_nonnegative ht i)] at hc
  have hu := hc.trans (exam_input_bound ht)
  dsimp [exposureKnownInput, focusPaidInput]
  split_ifs <;> linarith

theorem exposure_known_input_continuous : Continuous exposureKnownInput := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp exam_input_continuous).sub continuous_const

/-- Only the already displayed question is received. Neither answer nor
the primary channel is supplied, on any realization or action history. -/
theorem exposure_known_input_labels (t : ℝ) :
    exposureKnownInput t 0 = 0 ∧ exposureKnownInput t 1 = 0 ∧
      exposureKnownInput t 5 = 0 := by
  norm_num [exposureKnownInput, focusPaidInput, examInput, exposureInput]

theorem exposure_physical_regular :
    PhysicalCoefficientRegularity (exposureInstance hν hlam 1).drift :=
  canonicalPresence_regular_of_primitives _
    (exposure_admission hν hlam (by norm_num : (0:ℝ)<1)).regular
    (exposure_admission hν hlam (by norm_num : (0:ℝ)<1)).presence_derivative_lipschitz

def exposureReferenceBound : ℝ := ‖(exposureHeldReference hν hlam 1 3).path‖

def exposureK : ℝ := fullBoxLipschitz (exposureInstance hν hlam 1).drift
  (exposure_physical_regular hν hlam) 200000 (exposureReferenceBound hν hlam+1)

/-- The original innovation loading is chosen after the complete compact
coefficient constant and the strict native margin. It is strictly positive. -/
def exposureNoise : ℝ := 1/(40000*Real.exp (6*exposureK hν hlam))

theorem exposure_noise_budget : 0 < exposureNoise hν hlam ∧
    learningCorridorError (exposureInstance hν hlam 1).drift
      (exposure_physical_regular hν hlam) 3 200000 (exposureReferenceBound hν hlam) 1
      0 (20*exposureNoise hν hlam) 0 0 = 1/1000 := by
  constructor
  · unfold exposureNoise
    positivity
  · unfold learningCorridorError
    change 2*(0+20*exposureNoise hν hlam+exposureK hν hlam*(0+0))*
      Real.exp (2*exposureK hν hlam*3) = 1/1000
    rw [show 2*exposureK hν hlam*3 = 6*exposureK hν hlam by ring]
    simp only [exposureNoise]
    field_simp
    ring

variable {Ω : Type*} [MeasurableSpace Ω]

def exposureWorld (G : EquationGround Ω Unit) :
    ConstructedWorld (exposureInstance hν hlam (exposureNoise hν hlam)) G where
  world := fun t _ _ ↦ exposureKnownInput t
  causal := {
    joint := exposure_known_input_continuous.measurable.comp
      (measurable_coe_nnreal_real.comp measurable_fst.fst)
    history_progressive := fun _ ↦ exposure_known_input_continuous.measurable.comp
      (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst))
    common_bound := Filter.Eventually.of_forall (fun _ _ _ _ _ ↦
      ⟨200000,by norm_num,fun t ht ↦ exposure_known_input_bound ht.1⟩) }
  nonnegative := fun _ _ _ _ ht ↦ exposure_known_input_nonnegative ht
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def exposureExperiment (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 6 1 Unit Unit Unit where
  mind := exposureInstance hν hlam (exposureNoise hν hlam)
  admission := exposure_admission hν hlam (exposure_noise_budget hν hlam).1
  constant := ⟨fun c _ ↦ exposureNoise hν hlam *
    (match c with | .inr (.inr (.inr _)) => 0 | _ => 1),fun _ ↦ by
      ext c j
      rcases c with c | (c | (c | c)) <;>
        simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance]⟩
  ground := G
  completed := hG
  world := exposureWorld hν hlam G
  start := ⟨fun _ ↦ (exposureHeldReference hν hlam 1 3).start,measurable_const⟩

theorem exposure_actual_input (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω)
    (hω : (exposureExperiment hν hlam G hG).data.toPhysicalBrownianData.Good ω)
    (t : ℝ) (ht : 0 ≤ t) :
    ((exposureExperiment hν hlam G hG).data.toPhysicalBrownianData.globalData ω).input t =
      exposureKnownInput t := by
  simp only [PhysicalGlobalData.input,PhysicalNoiseData.globalData,hω,ite_true,max_eq_left ht]
  rfl

end
end MindFormal.OmissionTests.L84
