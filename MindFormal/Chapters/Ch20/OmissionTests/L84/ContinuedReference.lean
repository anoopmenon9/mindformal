import MindFormal.Chapters.Ch20.OmissionTests.L84.PairedWorlds
import MindFormal.Chapters.Ch20.OmissionTests.L84.ReferenceEndpoint
import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureControl

set_option linter.style.header false

/-! A complete full-II/III/D4 reference for the continued member of the
actual paired program, including its closed examination endpoint. The
focus payment is on the known cue, and all outputs remain unreturned. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)

def maskedHeldReference (noise : ℝ) (H : ℝ≥0) :
    LearningReference (exposureInstance hν hlam noise).drift H :=
  nativeExposureReference hν hlam (by norm_num) noise
    (concreteMaskedReference hν hlam (by norm_num) noise H) rfl
    (fun t ht ↦ by rw [concrete_masked_input]; norm_num; linarith [masked_input_lower ht.1])

theorem masked_held_path (noise : ℝ) (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    (maskedHeldReference hν hlam noise H).path t = maskedExamState t :=
  concrete_masked_path hν hlam (by norm_num) noise H t

theorem masked_held_input (noise : ℝ) (H : ℝ≥0) (t : ℝ) :
    (maskedHeldReference hν hlam noise H).input t = maskedKnownInput t := by
  change focusPaidInput (↑(1:ℚ))
    ((concreteMaskedReference hν hlam (by norm_num) noise H).input t) = _
  rw [concrete_masked_input]
  norm_num [maskedKnownInput]

def continuedReference (noise : ℝ) :
    LearningReference (exposureInstance hν hlam noise).drift 3 :=
  omissionEndpointReference (maskedHeldReference hν hlam noise 3) (instructionOnly 0)
    (fun i ↦ (instruction_only_bounds (by norm_num) i).1)

theorem continued_reference_path (noise : ℝ) (t : HorizonTime ((3 : ℝ≥0) : ℝ)) :
    (continuedReference hν hlam noise).path t = maskedExamState t :=
  masked_held_path hν hlam noise 3 t

theorem continued_reference_start (noise : ℝ) :
    (continuedReference hν hlam noise).start.val = omissionStart :=
  concrete_masked_start hν hlam (by norm_num) noise 3

theorem continued_reference_input (noise : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    (continuedReference hν hlam noise).input t = pairedInput true t := by
  by_cases he : t = 3
  · subst t
    norm_num [continuedReference,omissionEndpointReference,pairedInput,Set.piecewise]
  · have hlt : t < 3 := lt_of_le_of_ne ht.2 he
    rw [continuedReference,omission_endpoint_input_before _ _ _ he,masked_held_input]
    simp only [pairedInput,hlt,ite_true]

theorem masked_focus_margins (s : PhysicalState 6 1 Unit Unit) (t : ℝ)
    (hclose : ‖s.val - maskedExamState t‖ ≤ 1 / 1000) (i : Fin 6) :
    (0 ≤ min (mindActivity s.val i) (mindActivity s.val i-1/2) ↔
      some (2:Fin 6) = some i) := by
  have h := (norm_le_pi_norm (s.val-maskedExamState t) (.inr (.inl i))).trans hclose
  change |mindActivity s.val i-(if i = 2 then exposureLevel else 0)| ≤ 1/1000 at h
  by_cases hi : i = 2
  · subst i
    simp only [ite_true,exposureLevel] at h
    constructor
    · intro _; rfl
    · intro _
      exact le_min (by linarith [(abs_le.mp h).1]) (by linarith [(abs_le.mp h).1])
  · simp only [hi,ite_false,sub_zero] at h
    constructor
    · intro hm
      have hh := (le_min_iff.mp hm).2
      linarith [(abs_le.mp h).2]
    · intro he
      exact False.elim (hi (Option.some.inj he).symm)

def continuedReferenceBound : ℝ := ‖(continuedReference hν hlam 1).path‖
def continuedInputBound : ℝ := 20*maskPeak+200000
def continuedK : ℝ := fullBoxLipschitz (exposureInstance hν hlam 1).drift
  (exposure_physical_regular hν hlam) continuedInputBound (continuedReferenceBound hν hlam+1)
def continuedMaxNoise : ℝ := 1/(40000*Real.exp (6*continuedK hν hlam))

/-- The common noise is fixed once for the mind. Its original rows pay
the full examination corridor, the later raw tail allowance and a finite
value-growth allowance. Each term in the minimum is strictly positive. -/
def pairedNoise : ℝ := min (continuedMaxNoise hν hlam)
  (min (1/10^100) (1/(10000*Real.exp (1000*(lam:ℝ)))))

theorem paired_noise_positive : 0 < pairedNoise hν hlam := by
  unfold pairedNoise continuedMaxNoise
  positivity

theorem paired_noise_small : 20*pairedNoise hν hlam ≤ 1/10^60 := by
  have hb := (min_le_right (continuedMaxNoise hν hlam)
    (min (1/10^100) (1/(10000*Real.exp (1000*(lam:ℝ)))))).trans (min_le_left _ _)
  change pairedNoise hν hlam ≤ 1/10^100 at hb
  norm_num at hb ⊢
  linarith

theorem paired_noise_corridor :
    learningCorridorError (exposureInstance hν hlam 1).drift
      (exposure_physical_regular hν hlam) 3 continuedInputBound
      (continuedReferenceBound hν hlam) 1 0 (20*pairedNoise hν hlam) 0 0 ≤ 1/1000 := by
  have hn : pairedNoise hν hlam ≤ continuedMaxNoise hν hlam := min_le_left _ _
  have hfull : 40*continuedMaxNoise hν hlam*Real.exp (6*continuedK hν hlam) = 1/1000 := by
    unfold continuedMaxNoise
    field_simp
    ring
  unfold learningCorridorError
  change 2*(0+20*pairedNoise hν hlam+continuedK hν hlam*(0+0))*
    Real.exp (2*continuedK hν hlam*3) ≤ 1/1000
  have he : 2*continuedK hν hlam*3 = 6*continuedK hν hlam := by ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 40))
    (Real.exp_pos (6*continuedK hν hlam)).le
  rw [hfull] at hm
  nlinarith

end
end MindFormal.OmissionTests.L84
