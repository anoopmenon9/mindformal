import MindFormal.Example.ResponsiveSearch.Primitives
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.ResponsivePerturbation.Reference

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The one-content paragraph-8 obstruction, with its two-value read and
all original positive writers. It uses the existing instance and world types. -/
namespace MindFormal.ResponsiveSearch.Settling
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
abbrev Coord := CoordinateIndex (Fin 1) 2 Unit Unit

/-- Rational primitive data supplies the unchanged paragraph 8 fields. Drive and gain
are replaced below by their printed nonlinear functions. No run is held. -/
def data (action : ℚ) : RationalMind 1 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/20
  β := 1/2
  η := ![1/1000,2/1000]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/50
  residue := fun _ ↦ 1/100
  presence := fun _ ↦ 1
  delivery := fun b _ ↦ if b = 0 then 1 else 2
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1/10000
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun b _ ↦ if b = 0 then 1/100 else -1/100
  outputActivity := 1
  outputValue := fun b _ ↦ if b = 0 then 1/100 else -1/100
  outputs := fun _ ↦ true
  awarenessBar := 1/5
  attentionBar := 1/4
  actionBar := action
  pause := fun _ ↦ 1/5
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun c ↦ match c with
    | .inl _ => 1/1000
    | .inr (.inl _) => 1/50
    | .inr (.inr (.inl (_,b,_))) => ![1/10,1/5] b
    | .inr (.inr (.inr _)) => 1/5
  schedule := []

/-- All finite primitive admission checks are independent of the action bar. -/
theorem data_admissible (action : ℚ) : (data action).Admissible := by
  constructor <;> (try dsimp only [data]) <;> decide +kernel

/-- The exact printed drive and gain on the original EquationInstance. -/
def mind (χ : ℝ) (action : ℚ := 1/4) : EquationInstance 1 2 Unit Unit Coord :=
  { (data action).toInstance (data_admissible action) χ with
    drive := drive, gain := gain
    reads := { ((data action).toInstance (data_admissible action) χ).reads with
      output := ⟨fun z ↦ PageFamily.score (1/100) z.val,
        (PageFamily.score_regular (1/100)).continuous.comp continuous_subtype_val⟩ } }

/-- paragraph 8's regularity derives from its scalar formulas, keeping the complete drift. -/
theorem regular {χ : ℝ} (hχ : 0 < χ) (action : ℚ) :
    PresenceIndependentRegularity (mind χ action).drift := by
  have h := ((data action).admission (data_admissible action) hχ).regular
  refine { h with
    drive := fun q _ ↦ drive_branch q
    gain := lipschitzOnBalls_of_locallyLipschitz gain_local _
    drive_growth := ?_
    gain_bound := ?_ }
  · refine ⟨2, by norm_num, fun u hu q hq v ↦ ?_⟩
    have hb := drive_bounds hu hq v
    change |drive u q v| ≤ _
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v]
  · refine ⟨3/10000, by norm_num, fun z _ ↦ ?_⟩
    change |gain z| ≤ _
    rw [abs_of_nonneg (by linarith [(gain_bounds z).1])]
    exact (gain_bounds z).2.le

/-- C1--C3 admission, at every positive mind-noise scale, with both source rates.
The Brownian ground and world are not behavioral premises of admission. -/
theorem admission {χ : ℝ} (hχ : 0 < χ) (action : ℚ := 1/4) :
    InstanceAdmission (mind χ action) := by
  have h := (data action).admission (data_admissible action) hχ
  refine { h with
    regular := regular hχ action
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz drive_local _
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [mind, drive]
    gain_positive := fun z _ ↦ lt_of_lt_of_le (by norm_num) (gain_bounds z).1
    gain_monotone := gain_monotone
    output_bounded_lipschitz := PageFamily.score_bounded_regular (1/100)
    output_lipschitz := (PageFamily.score_regular (1/100)).comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    output_growth := PageFamily.score_growth (by norm_num)
    output_activity_monotone := fun _ _ _ h ↦ add_le_add h le_rfl
    output_value_monotone := PageFamily.score_value_monotone (by norm_num) }
  · intro q _ v u _ w _ huw
    change drive u q v ≤ drive w q v
    dsimp [drive]
    have hv := (PageFamily.value_bounds v).1
    nlinarith
  · intro u _ v
    change drive u 0 v < drive u 1 v
    simp only [drive, zero_div, add_zero]
    linarith
  · intro u hu q _ v w hvw
    have h0 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ()))
      (abs_nonneg (w 0 ())) (hvw 0 ())
    have h1 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ()))
      (abs_nonneg (w 1 ())) (hvw 1 ())
    change drive u q v ≤ drive u q w
    dsimp [drive, Saturation.magnitude]
    nlinarith
  · intro u hu q hq v b t
    have hall (w : Values) : |drive u q w| ≤ (102/100:ℝ)*u+1/50 := by
      have hb := drive_bounds hu hq w
      exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
    exact ⟨(102/100:ℝ)*u+1/50, fun _ ↦ hall _⟩


/-- The bounded signed-value read is above its negative action bar at every physical state. -/
theorem output_eligible (χ : ℝ) (z : NativeReadState 2 Unit) :
    -(3/100:ℝ) < (mind χ (-3/100)).reads.output z := by
  have hh := (abs_lt.mp (PageFamily.score_error (by norm_num : (0:ℝ)<1/100) z.val)).1
  have hx := z.property
  change -(3/100:ℝ) < PageFamily.score (1/100) z.val
  linarith

/-- An alternating retained response is a bounded function of the strict past act count. -/
def input (h : FiniteActionHistory (Fin 1)) : Fin 1 → ℝ :=
  fun _ ↦ if Even (nextIndex h) then 1 else 4

theorem input_measurable : Measurable input := by
  have hi : Measurable (fun k : ℕ ↦ if Even k then (1:ℝ) else 4) := measurable_of_countable _
  exact Measurable.of_eval fun _ ↦ hi.comp nextIndex_measurable

theorem input_bounds (h : FiniteActionHistory (Fin 1)) (i : Fin 1) :
    input h i ∈ Icc (1:ℝ) 4 := by
  dsimp [input]; split_ifs <;> constructor <;> norm_num

theorem input_norm (h : FiniteActionHistory (Fin 1)) : ‖input h‖ ≤ 4 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  exact abs_le.mpr ⟨by linarith [(input_bounds h i).1],(input_bounds h i).2⟩

end
end MindFormal.ResponsiveSearch.Settling
