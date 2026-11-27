import MindFormal.Example.InspectionTiming.Primitives
import MindFormal.Run.Ground

set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-! 03.21 paragraph 8: exactly one four-content, two-value admitted instance.
Fin indices 0,1,2 stand for printed labels 1,2,3; index 3 is the primary p. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 4) 2 Unit Unit

/-- SF1.17's independently declared preparation value. -/
def utility (i : Fin 4) : ℚ := ![1/20, 1/4, 3/10, 0] i

/-- Rational primitive data supply every unchanged admission field. Only
the drive and gain are replaced below by their exact SF1.17 formulas. -/
def data : RationalMind 4 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/10
  β := 1/2
  η := fun b ↦ if b = 0 then 1/100000000 else 2/100000000
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/100000000
  residue := fun _ ↦ 1/100000000
  presence := fun _ ↦ 1
  delivery := fun b _ ↦ if b = 0 then 1 else 1/2
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1/100000000
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {3}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun b _ ↦ if b = 0 then 1 else -1
  outputs := fun i ↦ i.val < 3
  awarenessBar := 1/100
  attentionBar := 3/100
  actionBar := 2/5
  pause := fun c ↦ if c then 4 else 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun c ↦ match c with
    | .inr (.inr (.inl (i,b,_))) => if b = 0 then utility i else 0
    | _ => 0
  schedule := []

theorem data_admissible : data.Admissible := by
  constructor <;> decide +kernel

/-- SF1.17 verbatim on the existing EquationInstance interface. -/
def mind : EquationInstance 4 2 Unit Unit Coord :=
  { data.toInstance data_admissible epsilon with
    drive := drive
    gain := PageFamily.gain epsilon }

@[simp] theorem mind_nu : mind.drift.activity.ν = 1 := by
  norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift]
@[simp] theorem mind_sigma : mind.drift.activity.σ = 1 := by
  norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift]
@[simp] theorem mind_g : mind.drift.activity.g = 1/10 := by
  norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift]

/-- Admission of the source functions. No read, event, certificate,
state trajectory or comparison bound is a hypothesis. -/
theorem admission : InstanceAdmission mind := by
  let h := data.admission data_admissible epsilon_pos
  have hregular : PresenceIndependentRegularity mind.drift := {
    h.regular with
    drive := fun q _ ↦ drive_branch_regular q
    gain := PageFamily.gain_regular epsilon
    drive_growth := drive_growth
    gain_bound := ⟨2*epsilon, by have := epsilon_pos; positivity, fun z hz ↦ by
      have hb := PageFamily.gain_bounds epsilon_pos z hz
      change |PageFamily.gain epsilon z| ≤ 2*epsilon
      rw [abs_of_pos (epsilon_pos.trans_le hb.1)]
      exact hb.2.le⟩ }
  refine { h with
    regular := hregular
    drive_bounded_lipschitz := drive_regular
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := fun q _ v ↦ (drive_input_mono q v).monotoneOn (Ici 0)
    drive_attended := fun u _ v ↦ drive_attended u v
    drive_magnitude_monotone := fun u hu q hq v w hw ↦ drive_magnitude_mono hu hq v w hw
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [mind,drive]
    gain_positive := fun z hz ↦ epsilon_pos.trans_le (PageFamily.gain_bounds epsilon_pos z hz).1
    gain_monotone := PageFamily.gain_mono epsilon_pos.le }
  intro u hu q hq v b t
  have hall (w : Values) : |drive u q w| ≤ (u+epsilon)*(1+2*epsilon) := by
    have hb := drive_bounds hu hq w
    rw [abs_of_nonneg (hu.trans hb.1)]
    exact hb.2
  exact ⟨(u+epsilon)*(1+2*epsilon),fun _ ↦ hall _⟩

/-- All activities, traces and links start at zero; the two-value bank
is the printed preparation, with empty records supplied by the run. -/
def start : PhysicalState 4 2 Unit Unit :=
  ⟨fun c ↦ (data.start c : ℝ), by
    constructor <;> intros <;> norm_num [data,mindActivity,mindTrace]⟩

@[simp] theorem start_x (i : Fin 4) : mindActivity start.val i = 0 := by
  simp [start,data,mindActivity]
@[simp] theorem start_r (i : Fin 4) (l : Unit) : mindTrace start.val i l = 0 := by
  simp [start,data,mindTrace]
@[simp] theorem start_W (i j : Fin 4) : mindRelation start.val i j = 0 := by
  simp [start,data,mindRelation]
@[simp] theorem start_v (i : Fin 4) (b : Fin 2) (t : Unit) :
    mindValue start.val i b t = if b = 0 then (utility i : ℝ) else 0 := by
  simp only [start,data,mindValue]
  split_ifs <;> simp

/-- The native reads retain the signed two-element bank in V, and Y=x. -/
theorem reads (z : NativeReadState 2 Unit) :
    mind.reads.attention z = z.val.1 ∧
      mind.reads.output z = z.val.1 + z.val.2 0 () - z.val.2 1 () := by
  simp [mind,data,RationalMind.toInstance,RationalMind.readMap,linearRead_apply,
    Fin.sum_univ_two]
  ring

/-- Linear presence, residue, identity response and the two rates remain
the source's, so later coefficient bounds concern the actual full writers. -/
theorem writers (r : Unit → ℝ) (z : Fin 2 → ℝ) :
    mind.presence r = r () ∧ mind.residue r = epsilon*r () ∧
      mind.response z = z ∧ mind.η 0 = epsilon ∧ mind.η 1 = 2*epsilon := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [mind,data,RationalMind.toInstance]
  · norm_num [mind,data,RationalMind.toInstance,epsilon]
  · ext b; fin_cases b <;> norm_num [mind,data,RationalMind.toInstance,Fin.sum_univ_two]
  · norm_num [mind,data,RationalMind.toInstance,epsilon]
  · norm_num [mind,data,RationalMind.toInstance,epsilon]

/-- Every nontrace scalar has its own independent source; no required
innovation is erased, and all amplitudes are fixed and strictly positive. -/
theorem loading (z : InstanceArguments 4 2 Unit Unit) (c j : Coord) :
    mind.amplitude z c j = match c with
      | .inr (.inr (.inr _)) => 0
      | _ => if j = c then epsilon else 0 := by
  rcases c with c | (c | (c | c)) <;> simp [mind,data,RationalMind.toInstance]
  all_goals split_ifs <;> norm_num

theorem mechanisms :
    mind.gain 0 < mind.gain (fun _ _ ↦ 1) ∧
      0 < mind.η 0 ∧ mind.η 0 < mind.η 1 ∧
      mind.drive 0 0 0 < mind.drive 0 1 0 ∧
      (∀ z i, 0 < mind.amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
      (∀ z i j, 0 < mind.amplitude z (.inl (i,j)) (.inl (i,j))) ∧
      (∀ z i b, 0 < mind.amplitude z (.inr (.inr (.inl (i,b,()))))
        (.inr (.inr (.inl (i,b,()))))) := by
  refine ⟨PageFamily.gain_nonconstant epsilon_pos, ?_, ?_, drive_attended 0 0,
    ?_, ?_, ?_⟩
  all_goals norm_num [mind,data,RationalMind.toInstance,epsilon]

end
end MindFormal.InspectionTiming
