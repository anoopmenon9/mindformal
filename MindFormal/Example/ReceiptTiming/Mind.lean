import MindFormal.Example.ReceiptTiming.Primitives
import MindFormal.Run.PhysicalCoupledFlow

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Content := Fin 4
abbrev Coord := CoordinateIndex Content 2 Unit Unit
abbrev Source := (Content × Content) ⊕ (Content ⊕ (Content × Fin 2 × Unit))

/-- The native priority order puts b first and a second. -/
def b : Content := 0
def a : Content := 1

def loading (c : Coord) (j : Source) : ℚ :=
  match c with
  | .inl ij => if j = .inl ij then 1 else 0
  | .inr (.inl i) => if j = .inr (.inl i) then 1 else 0
  | .inr (.inr (.inl iba)) => if j = .inr (.inr iba) then 1 else 0
  | .inr (.inr (.inr _)) => 0

/-- Rational primitive skeleton; the literal real-parameter fields are replaced
below. Its start is blank and its two primary channels are distinct. -/
def data : RationalMind 4 2 Unit Unit Source where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/10
  β := 1/2
  η := fun d ↦ if d=0 then 1 else 2
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1
  presence := fun _ ↦ 1
  delivery := fun d i ↦ if i=(if d=0 then 2 else 3) then 1 else 0
  response := fun d e ↦ if d=e then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {2,3}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun d _ ↦ if d=0 then 1 else -1
  outputs := fun i ↦ decide (i<2)
  awarenessBar := 1/5
  attentionBar := 3/10
  actionBar := -1
  pause := fun focus ↦ if focus then 1 else 10
  loading := loading
  start := fun _ ↦ 0
  schedule := []

set_option maxRecDepth 10000 in
theorem data_admissible : data.Admissible := by decide +kernel

def deliveryMap (ε : ℝ) :
    ({i // i ∈ data.primary} → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ε⁻¹ • data.deliveryMap

/-- W0.1--W0.2, with all twenty-eight nontrace innovation coordinates. -/
def mind (ε : ℝ) : EquationInstance 4 2 Unit Unit Source :=
  { data.toInstance data_admissible ε with
    drive := drive ε
    residue := fun r ↦ ε*r ()
    gain := gain ε
    delivery := deliveryMap ε }

theorem source_count : Fintype.card Source = 28 := by decide +kernel

theorem delivery_nonnegative {ε : ℝ} (hε : 0 < ε)
    (u : {i // i ∈ data.primary} → ℝ) (hu : 0 ≤ u) : 0 ≤ deliveryMap ε u := by
  have h := (data.admission data_admissible hε).delivery_nonnegative u hu
  rw [data.delivery_eq data_admissible ε] at h
  intro d
  exact mul_nonneg (inv_nonneg.mpr hε.le) (h d)

theorem regular {ε : ℝ} (hε : 0 < ε) :
    PresenceIndependentRegularity (mind ε).drift := by
  have h := (data.admission data_admissible hε).regular
  let R : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (deliveryMap ε).comp data.restrictMap
  refine { h with
    drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (drive_branch_regular ε q) _
    residue := lipschitzOnBalls_of_locallyLipschitz
      (localLipschitz_real_mul (LocallyLipschitz.const ε)
        (LipschitzWith.eval ()).locallyLipschitz) _
    reward := lipschitzOnBalls_of_locallyLipschitz R.lipschitzWith.locallyLipschitz _
    gain := lipschitzOnBalls_of_locallyLipschitz (gain_regular ε) _
    drive_growth := ?_
    reward_growth := primitiveGrowth_of_lipschitz R.lipschitzWith _
    gain_bound := ?_ }
  · refine ⟨1+3*ε,by positivity,fun u hu q hq v ↦ ?_⟩
    have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
    have hb := drive_bounds hε.le hu hq' v
    change |drive ε u q v| ≤ _
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v]
  · refine ⟨2*ε,by positivity,fun z _ ↦ ?_⟩
    change |gain ε z| ≤ _
    rw [abs_of_pos (hε.trans_le (gain_bounds hε z).1)]
    exact (gain_bounds hε z).2.le

/-- Literal W0 admission is proved from the formulas for every positive ε.
Neither a run, acquisition, tube, native record nor event is supplied. -/
theorem admission {ε : ℝ} (hε : 0 < ε) : InstanceAdmission (mind ε) := by
  have h := data.admission data_admissible hε
  let R : (Unit → ℝ) →L[ℝ] ℝ := ε • ContinuousLinearMap.proj ()
  have hq' {q : ℝ} (hq : q ∈ ({0,1}:Set ℝ)) : 0 ≤ q ∧ q ≤ 1 := by
    rcases hq with rfl | hq <;> simp_all
  refine { h with
    regular := regular hε
    drive_bounded_lipschitz :=
      lipschitzOnBalls_of_locallyLipschitz (drive_joint_regular ε) _
    residue_growth := primitiveGrowth_of_lipschitz R.lipschitzWith _
    delivery_lipschitz :=
      lipschitzOnBalls_of_locallyLipschitz (deliveryMap ε).lipschitzWith.locallyLipschitz _
    delivery_growth := primitiveGrowth_of_lipschitz (deliveryMap ε).lipschitzWith _
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hε.le hu (hq' hq) v).1
    drive_input_monotone := fun q _ v ↦ (drive_input_mono hε.le q v).monotoneOn _
    drive_attended := fun u _ v ↦ drive_attended hε u v
    drive_magnitude_monotone := fun u hu q _ v w hw ↦
      drive_magnitude_mono hε.le hu q v w hw
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [mind,drive]
    gain_positive := fun z _ ↦ hε.trans_le (gain_bounds hε z).1
    gain_monotone := gain_monotone hε.le
    delivery_nonnegative := delivery_nonnegative hε
    delivery_zero := (deliveryMap ε).map_zero }
  intro u hu q hq v d t
  have hall (w : Values) : |drive ε u q w| ≤ (1+2*ε)*u+ε := by
    have hb := drive_bounds hε.le hu (hq' hq) w
    exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩
  exact ⟨(1+2*ε)*u+ε,fun _ ↦ hall _⟩

def start : PhysicalState 4 2 Unit Unit :=
  ⟨0, ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩

theorem start_blank : start.val = 0 := rfl

def constantNoise (ε : ℝ) : ConstantInstanceNoise (mind ε) :=
  ⟨fun c j ↦ ε*(loading c j : ℝ), fun _ ↦ rfl⟩

end
end MindFormal.ReceiptTiming
