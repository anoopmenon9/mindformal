import MindFormal.Chapters.Ch20.OmissionTests.L84.InstructionWindow
import MindFormal.Chapters.Ch20.OmissionTests.L84.ConcreteMaskedReference

set_option linter.style.header false

/-! The particular allowed omission worlds. Both receive the same
instruction, rest and query program on every action history. Only the
known cue differs during examination. Behavioral outcomes are not fields. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def maskedKnownInput (t : ℝ) : Fin 6 → ℝ := focusPaidInput 1 (maskedExamInput t)

theorem masked_known_nonnegative {t : ℝ} (ht : 0 ≤ t) : 0 ≤ maskedKnownInput t := by
  intro i
  change 0 ≤ maskedKnownInput t i
  unfold maskedKnownInput focusPaidInput
  by_cases hi : i = 2
  · subst i
    simp only [ite_true]
    linarith [masked_input_lower ht]
  · simp only [hi,ite_false,sub_zero]
    exact masked_input_nonnegative ht i

theorem masked_known_bound {t : ℝ} (ht : 0 ≤ t) :
    ‖maskedKnownInput t‖ ≤ 20 * maskPeak + 200000 := by
  have hP : 0 ≤ maskPeak := by norm_num [maskPeak]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 20 * maskPeak + 200000)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (masked_known_nonnegative ht i)]
  have hc := norm_le_pi_norm (maskedExamInput t) i
  rw [Real.norm_eq_abs,abs_of_nonneg (masked_input_nonnegative ht i)] at hc
  have hb := hc.trans (masked_input_bound ht)
  dsimp [maskedKnownInput,focusPaidInput]
  split_ifs <;> linarith

theorem masked_known_continuous : Continuous maskedKnownInput := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp masked_input_continuous).sub continuous_const

theorem instruction_only_continuous : Continuous instructionOnly := by
  apply continuous_pi
  intro i
  dsimp [instructionOnly,maskedQuestion,maskInstruction]
  split_ifs <;> fun_prop

def omissionQuery (i : Fin 6) : ℝ := if i = 2 ∨ i = 3 ∨ i = 4 then 500 else 0

def pairedInput (continued : Bool) (t : ℝ) : Fin 6 → ℝ :=
  if t < 3 then (if continued then maskedKnownInput t else instructionOnly t)
  else if t < 4 then instructionOnly (t-3) else omissionQuery

theorem paired_input_measurable (b : Bool) : Measurable (pairedInput b) := by
  have he : Measurable (fun t : ℝ ↦ if b then maskedKnownInput t else instructionOnly t) := by
    cases b
    · exact instruction_only_continuous.measurable
    · exact masked_known_continuous.measurable
  have hr : Measurable (fun t : ℝ ↦ instructionOnly (t-3)) :=
    instruction_only_continuous.measurable.comp (measurable_id.sub_const 3)
  exact he.piecewise measurableSet_Iio (hr.piecewise measurableSet_Iio measurable_const)

theorem paired_input_nonnegative (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ pairedInput b t := by
  unfold pairedInput
  split_ifs with h3 hb h4
  · exact masked_known_nonnegative ht
  · exact fun i ↦ (instruction_only_bounds ht i).1
  · exact fun i ↦ (instruction_only_bounds (by linarith : 0 ≤ t-3) i).1
  · intro i
    dsimp [omissionQuery]
    split_ifs <;> norm_num

theorem paired_input_bound (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    ‖pairedInput b t‖ ≤ 20 * maskPeak + 200000 := by
  have hP : 0 ≤ maskPeak := by norm_num [maskPeak]
  have hcap : (10 ^ 12 : ℝ) ≤ 20 * maskPeak + 200000 := by norm_num [maskPeak]
  unfold pairedInput
  split_ifs with h3 hb h4
  · exact masked_known_bound ht
  · apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 20 * maskPeak + 200000)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (instruction_only_bounds ht i).1]
    exact (instruction_only_bounds ht i).2.trans hcap
  · apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 20 * maskPeak + 200000)).mpr
    intro i
    have hs : 0 ≤ t-3 := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (instruction_only_bounds hs i).1]
    exact (instruction_only_bounds hs i).2.trans hcap
  · apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 20 * maskPeak + 200000)).mpr
    intro i
    dsimp [omissionQuery]
    split_ifs <;> norm_num [maskPeak]

/-- Neither world returns a response or primary delivery, including
during the common query. This holds on every input time. -/
theorem paired_input_labels (b : Bool) (t : ℝ) :
    pairedInput b t 0 = 0 ∧ pairedInput b t 1 = 0 ∧ pairedInput b t 5 = 0 := by
  unfold pairedInput
  split_ifs <;> norm_num [maskedKnownInput,focusPaidInput,maskedExamInput,maskedInput,
    instructionOnly,omissionQuery]

theorem paired_input_common {t : ℝ} (ht : 3 ≤ t) :
    pairedInput false t = pairedInput true t := by
  simp [pairedInput,not_lt.mpr ht]

theorem paired_input_only_cue {t : ℝ} (ht : t < 3) (i : Fin 6) (hi : i ≠ 2) :
    pairedInput false t i = pairedInput true t i := by
  simp [pairedInput,ht,maskedKnownInput,focusPaidInput,maskedExamInput,maskedInput,
    instructionOnly,hi]

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

def pairedWorld (G : EquationGround Ω Unit) (noise : ℝ) (b : Bool) :
    ConstructedWorld (exposureInstance hν hlam noise) G where
  world := fun t _ _ ↦ pairedInput b t
  causal := {
    joint := (paired_input_measurable b).comp
      (measurable_coe_nnreal_real.comp measurable_fst.fst)
    history_progressive := fun _ ↦ (paired_input_measurable b).comp
      (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst))
    common_bound := Filter.Eventually.of_forall (fun _ _ _ _ _ ↦
      ⟨20 * maskPeak + 200000,by norm_num [maskPeak],fun t ht ↦ paired_input_bound b ht.1⟩) }
  nonnegative := fun _ _ _ _ ht ↦ paired_input_nonnegative b ht
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- The two complete worlds share a mind, start and probability ground.
Their construction is an admission/input result; it supplies no desired
hit, action label, learned preparation or probability comparison. -/
def pairedExperiment (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (noise : ℝ) (hn : 0 < noise) (b : Bool) : AdmittedExperiment Ω 6 1 Unit Unit Unit where
  mind := exposureInstance hν hlam noise
  admission := exposure_admission hν hlam hn
  constant := ⟨fun c _ ↦ noise *
    (match c with | .inr (.inr (.inr _)) => 0 | _ => 1),fun _ ↦ by
      ext c j
      rcases c with c | (c | (c | c)) <;>
        simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance]⟩
  ground := G
  completed := hG
  world := pairedWorld hν hlam G noise b
  start := ⟨fun _ ↦ ⟨omissionStart,exposureState_physical (by norm_num [exposureLevel]) _ _ _⟩,
    measurable_const⟩

theorem paired_actual_input (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (noise : ℝ) (hn : 0 < noise) (b : Bool) (ω : Ω)
    (hω : (pairedExperiment hν hlam G hG noise hn b).data.toPhysicalBrownianData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((pairedExperiment hν hlam G hG noise hn b).data.toPhysicalBrownianData.globalData ω).input t =
      pairedInput b t := by
  simp only [PhysicalGlobalData.input,PhysicalNoiseData.globalData,hω,ite_true,max_eq_left ht]
  rfl

end
end MindFormal.OmissionTests.L84
