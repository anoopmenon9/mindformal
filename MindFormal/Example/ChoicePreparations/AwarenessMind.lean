import MindFormal.Example.PageFunctions

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The exact two-content instance of 16.9. Content 0 is the output;
content 1 is the sensed primary channel. Each nontrace coordinate has its
own source. The two unused trace source labels have zero loading. -/
namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set
open scoped NNReal BigOperators

abbrev Coord := CoordinateIndex (Fin 2) 2 Unit Unit

/-- 16.9's rational primitives, before its bounded nonconstant gain and
the separate activity amplitude are installed. -/
def data : RationalMind 2 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/2
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1
  presence := fun _ ↦ 1
  delivery := fun b _ ↦ if b = 0 then 1 else 1/2
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := {1}
  primary := {1}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 0
  outputValue := fun b _ ↦ if b = 0 then 1 else -1
  outputs := fun i ↦ decide (i = 0)
  awarenessBar := 1
  attentionBar := 1
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

/-- All finite primitive admission tests hold for the printed data. -/
theorem data_admissible : data.Admissible := by
  decide +kernel

/-- Exactly the activity coordinates are scaled by ε; relation and
value innovations have unit independent loadings, and traces have none. -/
def loading (ε : ℝ) (c j : Coord) : ℝ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | .inr (.inl _) => if j = c then ε else 0
  | _ => if j = c then 1 else 0

/-- 16.9's instance, with both full writers and its surprise-dependent gain. -/
def mind (ε : ℝ) : EquationInstance 2 2 Unit Unit Coord :=
  { data.toInstance data_admissible 1 with
    gain := PageFamily.gain 1
    amplitude := fun _ ↦ loading ε }

/-- C1 regularity retains the exact nonlinear gain; no constant-gain
substitute is used for either relation-writing contribution. -/
theorem regular (ε : ℝ) : PresenceIndependentRegularity (mind ε).drift := by
  let A := data.admission data_admissible (by norm_num : (0:ℝ) < 1)
  exact { A.regular with
    gain := PageFamily.gain_regular 1
    gain_bound := ⟨2, by norm_num, fun z hz ↦ by
      have h := PageFamily.gain_bounds (by norm_num : (0:ℝ) < 1) z hz
      change |PageFamily.gain 1 z| ≤ 2
      rw [abs_of_pos (by linarith)]
      linarith⟩ }

/-- The specified family is admitted for every strictly positive
activity loading, with no required innovation removed. -/
theorem admitted {ε : ℝ} (hε : 0 < ε) : InstanceAdmission (mind ε) := by
  let A := data.admission data_admissible (by norm_num : (0:ℝ) < 1)
  refine { A with
    regular := regular ε
    gain_positive := ?_
    gain_monotone := PageFamily.gain_mono (by norm_num : (0:ℝ) ≤ 1)
    amplitude_lipschitz := ?_
    amplitude_growth := ?_
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := ?_ }
  · intro z hz
    have h := (PageFamily.gain_bounds (by norm_num : (0:ℝ) < 1) z hz).1
    change 0 < PageFamily.gain 1 z
    linarith
  · exact lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const _) _
  · exact primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
  · refine ⟨ε, fun z hz i ↦ ?_⟩
    change ‖fun j : Coord ↦ if j = Sum.inr (Sum.inl i) then ε else 0‖ ≤ ε
    apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro j
    split_ifs <;> simp [abs_of_pos hε, hε.le]
  · intro z hz i he
    have hh : ε = 0 := by simpa [mind, loading] using congrFun he (.inr (.inl i))
    exact hε.ne' hh
  · intro z hz i j he
    have hh := congrFun he (.inl (i,j))
    simp [mind, loading] at hh
  · intro z hz i t he
    have hh := congrFun (congrFun he 0) (.inr (.inr (.inl (i,0,t))))
    simp [mind, loading] at hh
  · intros
    rfl

/-- The constant matrix is the mind's own amplitude at every argument. -/
def constant (ε : ℝ) : ConstantInstanceNoise (mind ε) := ⟨loading ε, fun _ ↦ rfl⟩

/-- III's two complete drifts cancel before any path, hold or noise
event is selected. Every value coordinate still has its full writer. -/
theorem value_drift_eq (ε : ℝ) (u q : Fin 2 → ℝ)
    (s : MindState (Fin 2) 2 Unit Unit) (i : Fin 2) :
    assembledDrift (mind ε).drift u q s (.inr (.inr (.inl (i,0,())))) =
      assembledDrift (mind ε).drift u q s (.inr (.inr (.inl (i,1,())))) := by
  rfl

/-- The native action read is the signed value contrast and has no
activity argument. The attention read remains the actual activity. -/
theorem reads (ε : ℝ) (s : NativeReadState 2 Unit) :
    (mind ε).reads.output s = s.val.2 0 () - s.val.2 1 () ∧
      (mind ε).reads.attention s = s.val.1 := by
  simp [mind, data, RationalMind.toInstance, RationalMind.readMap,
    linearRead_apply, Fin.sum_univ_succ, sub_eq_add_neg]

/-- The source's gain is nonconstant, bounded and strictly positive. -/
theorem gain_properties (ε : ℝ) :
    (mind ε).gain 0 < (mind ε).gain (fun _ _ ↦ 1) ∧
      ∀ z, 0 ≤ z → 1 ≤ (mind ε).gain z ∧ (mind ε).gain z < 2 := by
  exact ⟨PageFamily.gain_nonconstant (by norm_num),
    fun z hz ↦ by simpa [mind] using PageFamily.gain_bounds (by norm_num : (0:ℝ) < 1) z hz⟩

end
end MindFormal.ChoicePreparations.Awareness
