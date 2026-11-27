import MindFormal.Example.PageFunctions
import MindFormal.Run.SupportRecords
set_option linter.style.header false

/-! Primitive candidate for EW1.11's finite ending comparison. Only
the generic primitive contracts of PageFunctions are used: bounded
magnitude-sensitive drive, bounded surprise gain, and signed tanh read.
No later chapter's acquisition, experiment, or behavioral result is used.
Admission and a native V qualification are proved here. The IV ending
pair and actual-gain variation are not proved by these primitive facts. -/
namespace MindFormal.ExaminationEndings
noncomputable section
open Set
open scoped NNReal BigOperators

def endingData (ν lam : ℚ) : RationalMind 1 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := ν
  σ := 1
  g := 1/100
  β := 1/2
  η := fun b ↦ if b = 0 then 1/10 else 1/5
  τ := fun _ ↦ 1
  rate := fun _ ↦ lam
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun b _ ↦ if b = 0 then 1 else 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 193/100
  actionBar := 0
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun c ↦ match c with
    | .inl _ => 0
    | _ => 1
  schedule := []

theorem endingData_admissible {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) :
    (endingData ν lam).Admissible := by
  constructor <;> (try dsimp only [endingData]) <;>
    (try assumption)
  all_goals first | decide +kernel | simp_all

/-- One mind shared by both input protocols. Every required scalar
innovation is positive constant noise; traces remain noiseless. -/
def endingMind {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (a m noise : ℝ) :
    EquationInstance 1 2 Unit Unit Unit :=
  let I := (endingData ν lam).toInstance (endingData_admissible hν hlam) noise
  { I with
    drive := PageFamily.drive a
    gain := PageFamily.gain m
    reads := { I.reads with
      output := ⟨fun z ↦ PageFamily.score a z.val,
        (PageFamily.score_regular a).continuous.comp continuous_subtype_val⟩
      actionBar := -3*a } }

/-- Admission uses primitive signs only. Values remain live in the
drive and V read, and surprise remains live in the complete II gain. -/
theorem endingMind_admission {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
    {a m noise : ℝ} (ha : 0 < a) (hm : 0 < m) (hn : 0 < noise) :
    InstanceAdmission (endingMind hν hlam a m noise) := by
  classical
  let h := (endingData ν lam).admission (endingData_admissible hν hlam) hn
  have hgrowth : ∃ K : ℝ, 0 ≤ K ∧ ∀ u, 0 ≤ u →
      ∀ q ∈ ({0,1}:Set ℝ), ∀ v : Fin 2 → Unit → ℝ,
      |PageFamily.drive a u q v| ≤ K*(1+u+‖v‖) := by
    refine ⟨1+3*a, by positivity, fun u hu q hq v ↦ ?_⟩
    have hb := PageFamily.drive_bounds ha.le hu hq v
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v, mul_nonneg ha.le hu,
      mul_nonneg ha.le (norm_nonneg v)]
  refine { h with
    regular := { h.regular with
      drive := fun q _ ↦ PageFamily.drive_branch_regular a q
      gain := PageFamily.gain_regular m
      drive_growth := hgrowth
      gain_bound := ⟨2*m, by positivity, fun z hz ↦ by
        have hb := PageFamily.gain_bounds hm z hz
        change |PageFamily.gain m z| ≤ 2*m
        rw [abs_of_pos (hm.trans_le hb.1)]
        exact hb.2.le⟩ }
    drive_bounded_lipschitz := PageFamily.drive_regular a
    drive_nonnegative := fun u hu q hq v ↦ hu.trans
      (PageFamily.drive_bounds ha.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ PageFamily.drive_input_mono ha.le q v
    drive_attended := fun u _ v ↦ by
      have he := PageFamily.drive_focus a u 0 1 v
      change PageFamily.drive a u 0 v < PageFamily.drive a u 1 v
      linarith
    drive_magnitude_monotone := fun u hu q _ v w hw ↦
      PageFamily.drive_magnitude_mono ha.le hu q v w hw
    drive_magnitude_bounded := by
      intro u hu q hq v b t
      have hall (w : Fin 2 → Unit → ℝ) : |PageFamily.drive a u q w| ≤ u+3*a := by
        have hb := PageFamily.drive_bounds ha.le hu hq w
        exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
      exact ⟨u+3*a, fun _ ↦ hall _⟩
    drive_zero := fun v ↦ by simp [endingMind, PageFamily.drive_zero_input]
    gain_positive := fun z hz ↦ hm.trans_le (PageFamily.gain_bounds hm z hz).1
    gain_monotone := PageFamily.gain_mono hm.le
    output_bounded_lipschitz := PageFamily.score_bounded_regular a
    output_lipschitz := (PageFamily.score_regular a).comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    output_growth := PageFamily.score_growth ha
    output_activity_monotone := fun v x y hxy ↦ add_le_add hxy le_rfl
    output_value_monotone := PageFamily.score_value_monotone ha }

def endingStart : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ match c with | .inl _ => 0 | _ => 1,
    by constructor <;> intros <;> norm_num [mindActivity, mindTrace]⟩

theorem endingMind_writers {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
    (a m noise : ℝ) (r : Unit → ℝ) (δ : Fin 2 → ℝ) :
    let I := endingMind hν hlam a m noise
    I.presence r = r () ∧ I.response δ = δ ∧
      I.η 0 = 1/10 ∧ I.η 1 = 1/5 ∧
      I.β = 1/2 ∧ I.τ () = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [endingMind, endingData, RationalMind.toInstance]
  · ext b
    fin_cases b <;> norm_num [endingMind, endingData, RationalMind.toInstance, Fin.sum_univ_two]
  all_goals norm_num [endingMind, endingData, RationalMind.toInstance]

/-- The actual initial state is prepared above IV's bar. This is a
state calculation; the later retained release margins remain open. -/
theorem endingMind_initial_attention {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
    (a m noise : ℝ) :
    0 ≤ (endingMind hν hlam a m noise).reads.guards true endingStart 0 := by
  norm_num [PhysicalNativeReads.guards, physicalReadState, endingMind,
    endingData, endingStart, RationalMind.toInstance, RationalMind.readMap,
    linearRead_apply, mindActivity, mindValue, Fin.sum_univ_two]

/-- V remains eligible for every physical state, so its initial act is
derived without a value-bank hold. This does not assert IV persistence. -/
theorem endingMind_output_qualifies {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
    {a : ℝ} (ha : 0 < a) (m noise : ℝ) (s : PhysicalState 1 2 Unit Unit) :
    0 ≤ (endingMind hν hlam a m noise).reads.guards false s 0 := by
  have he := PageFamily.score_error ha (physicalReadState 0 s).val
  have hx := s.property.1 0
  have hb := (abs_lt.mp he).1
  change 0 ≤ PageFamily.score a (physicalReadState 0 s).val-(-3*a)
  have hr : (physicalReadState 0 s).val.1 = mindActivity s.val 0 := rfl
  rw [hr] at hb
  linarith

end
end MindFormal.ExaminationEndings
