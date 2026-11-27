import MindFormal.Example.ContractPresentation.Primitives
import MindFormal.Run.PhysicalCoupledFlow

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The twelve-content instance of 17.15(1.6), including two primary carriers,
all 180 independent noisy coordinates, both unequal value rates and native clocks. -/
namespace MindFormal.ContractPresentation
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Finite rational fields; the real ε-dependent fields are replaced below. -/
def data : RationalMind 12 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1/2
  g := 1/20
  β := 1/2
  η := ![1,2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ -1
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if i = (if b=0 then 10 else 11) then 1 else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {10,11}
  attentionActivity := 1
  attentionValue := fun b _ ↦ if b=0 then 1 else -1
  outputActivity := 1
  outputValue := fun b _ ↦ if b=0 then 1 else -1
  outputs := fun i ↦ decide (i=0 ∨ i=1)
  awarenessBar := 1/20
  attentionBar := 1/10
  actionBar := 3/10
  pause := fun _ ↦ 1/5
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by
  constructor <;> (try dsimp only [data]) <;> decide +kernel

/-- Exact real-parameter family. The action pause is log 16, not a rounded clock. -/
def mind (ε : ℝ) : EquationInstance 12 2 Unit Unit Coord :=
  { data.toInstance data_admissible (ε^2) with
    η := fun b ↦ if b=0 then ε else 2*ε
    drive := PageFamily.drive ε
    residue := fun r ↦ -ε*r ()
    gain := gain ε
    reads := { (data.toInstance data_admissible (ε^2)).reads with
      attention := read ε }
    pause := fun attention ↦ if attention then 1/5 else horizon }

theorem regular {ε : ℝ} (hε : 0 < ε) : PresenceIndependentRegularity (mind ε).drift := by
  have h := (data.admission data_admissible (sq_pos_of_pos hε)).regular
  refine { h with
    drive := fun q _ ↦ PageFamily.drive_branch_regular ε q
    residue := lipschitzOnBalls_of_locallyLipschitz
      (localLipschitz_real_mul (LocallyLipschitz.const (-ε))
        (LipschitzWith.eval ()).locallyLipschitz) _
    gain := lipschitzOnBalls_of_locallyLipschitz (gain_regular ε) _
    drive_growth := ?_
    gain_bound := ?_ }
  · refine ⟨1+3*ε,by positivity,fun u hu q hq v ↦ ?_⟩
    have hb := PageFamily.drive_bounds hε.le hu hq v
    change |PageFamily.drive ε u q v| ≤ _
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v]
  · refine ⟨3*ε,by positivity,fun z _ ↦ ?_⟩
    change |gain ε z| ≤ _
    rw [abs_of_pos (hε.trans_le (gain_bounds hε z).1)]
    exact (gain_bounds hε z).2.le

/-- Every C1--C3 field is derived; no native state, enclosure or act is assumed. -/
theorem admission {ε : ℝ} (hε : 0 < ε) : InstanceAdmission (mind ε) := by
  have h := data.admission data_admissible (sq_pos_of_pos hε)
  let R : (Unit → ℝ) →L[ℝ] ℝ := (-ε) • ContinuousLinearMap.proj ()
  refine { h with
    learning_positive := ?_
    pause_positive := ?_
    regular := regular hε
    drive_bounded_lipschitz := PageFamily.drive_regular ε
    residue_growth := primitiveGrowth_of_lipschitz R.lipschitzWith _
    attention_bounded_lipschitz := fun _ _ ↦ ⟨_,(read_lipschitz ε).lipschitzOnWith⟩
    attention_lipschitz := (read_lipschitz ε).locallyLipschitz
    attention_growth := read_growth ε
    attention_activity_monotone := read_activity ε
    attention_value_monotone := read_value hε.le
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (PageFamily.drive_bounds hε.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ PageFamily.drive_input_mono hε.le q v
    drive_attended := ?_
    drive_magnitude_monotone := fun u hu q _ v w hw ↦
      PageFamily.drive_magnitude_mono hε.le hu q v w hw
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [mind,PageFamily.drive_zero_input]
    gain_positive := fun z _ ↦ hε.trans_le (gain_bounds hε z).1
    gain_monotone := gain_mono hε.le }
  · intro b
    change 0 < if b=0 then ε else 2*ε
    split_ifs <;> positivity
  · intro b
    cases b
    · exact horizon_pos
    · norm_num [mind]
  · intro u _ v
    have hh := PageFamily.drive_focus ε u 0 1 v
    change PageFamily.drive ε u 0 v < PageFamily.drive ε u 1 v
    linarith
  · intro u hu q hq v b t
    have hall (w : Values) : |(mind ε).drive u q w| ≤ u+3*ε := by
      have hb := PageFamily.drive_bounds hε.le hu hq w
      change |PageFamily.drive ε u q w| ≤ _
      exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩
    exact ⟨u+3*ε,fun _ ↦ hall _⟩

/-- Independent loading ε² on every activity, relation and scalar value. -/
theorem amplitude_eq (ε : ℝ) (z : InstanceArguments 12 2 Unit Unit) (c j : Coord) :
    (mind ε).amplitude z c j = match c with
      | .inr (.inr (.inr _)) => 0
      | _ => if j=c then ε^2 else 0 := by
  rcases c with c | (c | (c | c)) <;>
    simp only [mind,RationalMind.toInstance,data]
  all_goals (try split_ifs) <;> norm_num

/-- Two output labels; swapping the favored output implements the converse source case. -/
def favored (reverse : Bool) : Fin 12 := if reverse then 1 else 0
def opposed (reverse : Bool) : Fin 12 := if reverse then 0 else 1

theorem favored_ne_opposed (reverse : Bool) : favored reverse ≠ opposed reverse := by
  cases reverse <;> decide

/-- The conditioned start, with zero links and all other values zero. -/
def start (reverse : Bool) : PhysicalState 12 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl i) => if i=0 ∨ i=1 then 1/5 else 0
    | .inr (.inr (.inl (i,b,_))) => if i=favored reverse ∧ b=0 then 1/5 else 0
    | .inr (.inr (.inr (i,_))) => if i=0 ∨ i=1 then 1/5 else 0,
   by constructor
      · intro i; simp only [mindActivity]; split_ifs <;> norm_num
      · intro i l; simp only [mindTrace]; split_ifs <;> norm_num⟩

theorem output_eq (ε : ℝ) (z : NativeReadState 2 Unit) :
    (mind ε).reads.output z = z.val.1+z.val.2 0 ()-z.val.2 1 () := by
  simp [mind,RationalMind.toInstance,RationalMind.readMap,linearRead_apply,
    data,Fin.sum_univ_succ]
  ring

theorem attention_eq (ε : ℝ) (z : NativeReadState 2 Unit) :
    (mind ε).reads.attention z = z.val.1+ε*(z.val.2 0 ()-z.val.2 1 ()) := read_eq ε z

end
end MindFormal.ContractPresentation
