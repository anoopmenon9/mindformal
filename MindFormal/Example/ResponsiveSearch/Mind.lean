import MindFormal.Example.ResponsiveSearch.Primitives
import MindFormal.Run.PhysicalCoupledFlow

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SR15's three contents, both value rates, independent nontrace innovations,
prepared state, and the separate deterministic-family threshold parameter. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Rational primitive data supplies the unchanged SR15 fields. Drive and gain
are replaced below by their printed nonlinear functions. No run is held. -/
def data (action : ℚ) : RationalMind 3 2 Unit Unit Coord where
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
  delivery := fun b i ↦ if i = 1 then 1/100 else if (b = 0 ∧ i = 0) ∨ (b = 1 ∧ i = 2) then 1 else 0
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
  outputs := fun i ↦ decide (i = 1)
  awarenessBar := 1/5
  attentionBar := 1/4
  actionBar := action
  pause := fun _ ↦ 1/5
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun c ↦ match c with
    | .inl _ => 1/1000
    | .inr (.inl i) => ![1/50,4/5,1/10] i
    | .inr (.inr (.inl (_,b,_))) => ![1/10,1/5] b
    | .inr (.inr (.inr _)) => 1/5
  schedule := []

/-- All finite primitive admission checks are independent of the action bar. -/
theorem data_admissible (action : ℚ) : (data action).Admissible := by
  constructor <;> (try dsimp only [data]) <;> decide +kernel

/-- The exact printed drive and gain on the original EquationInstance. -/
def mind (χ : ℝ) (action : ℚ := 1/4) : EquationInstance 3 2 Unit Unit Coord :=
  { (data action).toInstance (data_admissible action) χ with drive := drive, gain := gain }

/-- SR15's regularity derives from its scalar formulas, keeping the complete drift. -/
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
    gain_monotone := gain_monotone }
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

/-- Source noise: each of the 18 nontrace rows has its own independent loading;
all three trace coordinates have zero innovation. -/
theorem amplitude_eq (χ : ℝ) (action : ℚ) (z : InstanceArguments 3 2 Unit Unit)
    (c j : Coord) : (mind χ action).amplitude z c j =
      match c with
      | .inr (.inr (.inr _)) => 0
      | _ => if j = c then χ else 0 := by
  rcases c with c | (c | (c | c)) <;>
    simp only [mind, RationalMind.toInstance, data]
  all_goals (try split_ifs) <;> norm_num

/-- SR15's initial state; only the output activity is changed in the discontinuity family. -/
def start (xj : ℝ := 4/5) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 1/1000
    | .inr (.inl i) => ![1/50,max xj 0,1/10] i
    | .inr (.inr (.inl (_,b,_))) => ![1/10,1/5] b
    | .inr (.inr (.inr _)) => 1/5,
   by constructor
      · intro i; fin_cases i <;> simp [mindActivity]
      · intro i l; norm_num [mindTrace]⟩

/-- The printed two-value native score, with both signs and no frozen bank. -/
theorem score_eq (χ : ℝ) (action : ℚ) (z : NativeReadState 2 Unit) :
    (mind χ action).reads.output z = z.val.1+(z.val.2 0 ()-z.val.2 1 ())/100 ∧
    (mind χ action).reads.attention z = z.val.1+(z.val.2 0 ()-z.val.2 1 ())/100 := by
  constructor <;> simp [mind,RationalMind.toInstance,RationalMind.readMap,
    linearRead_apply,data,Fin.sum_univ_succ] <;> ring

end
end MindFormal.ResponsiveSearch
