import MindFormal.Example.A617Transaction.Functions
import MindFormal.Run.ConstantAdapter
set_option linter.style.header false
set_option maxRecDepth 4096

/-! An explicit finite five-source admitted mind. The two quoting labels
share their family drivers; activity alone has a stochastic physical floor. -/

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set
open A595Trade.Exclusion hiding drive drive_regular drive_branch drive_bounds drive_order
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 3) 2 Unit (Fin 2)

def source : Coord → Fin 5
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (_, b, _))) => if b=0 then 2 else 3
  | .inr (.inr (.inr _)) => 0

def base : RationalMind 3 2 Unit (Fin 2) (Fin 5) where
  horizons := [()]
  rates := [0,1]
  ν := 1
  σ := 1
  g := 1/10
  β := 1/2
  η := fun b ↦ if b=0 then 1 else 2
  τ := fun _ ↦ 1
  rate := fun l ↦ if l=0 then 1 else 2
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if i=0 then (if b=0 then 1 else 1/2) else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {0}
  attentionActivity := 0
  attentionValue := fun _ _ ↦ 0
  outputActivity := 0
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ decide (i ≠ 0)
  awarenessBar := 0
  attentionBar := 0
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=source c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem base_admitted : base.Admissible := by decide +kernel

def mind (ε : ℝ) : EquationInstance 3 2 Unit (Fin 2) (Fin 5) :=
  {base.toInstance base_admitted ε with
    drive := drive ε
    residue := fun r ↦ ε*presence r
    presence := presence
    gain := gain ε
    reads := { (base.toInstance base_admitted ε).reads with
      attention := ⟨fun _ ↦ 1, continuous_const⟩
      output := ⟨fun z ↦ output z.val, output_local.continuous⟩ } }

theorem residue_regular (ε : ℝ) : LipschitzOnBalls (fun r ↦ ε*presence r) {r | 0 ≤ r} := by
  intro R hR
  obtain ⟨K, hK⟩ := presence_regular R hR
  refine ⟨‖ε‖₊*K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa only [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnnorm,
    Real.norm_eq_abs, mul_assoc] using
    mul_le_mul_of_nonneg_left (hK.dist_le_mul x hx y hy) (abs_nonneg ε)

theorem regular {ε : ℝ} (hε : 0 < ε) : PresenceIndependentRegularity (mind ε).drift := by
  let A := base.admission base_admitted hε
  refine {A.regular with
    drive := fun q _ ↦ drive_branch ε q
    residue := residue_regular ε
    presence := presence_regular
    gain := gain_regular ε
    drive_growth := ?_
    gain_bound := ?_}
  · refine ⟨1+3*ε, by positivity, fun u hu q hq v ↦ ?_⟩
    have hb := drive_bounds hε.le hu hq v
    change |drive ε u q v| ≤ _
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans (by nlinarith [norm_nonneg v])
  · refine ⟨1+2*ε, by positivity, fun z hz ↦ ?_⟩
    have hb := gain_bounds hε.le z hz
    change |gain ε z| ≤ _
    rw [abs_of_pos (by linarith)]
    exact hb.2

theorem admission {ε : ℝ} (hε : 0 < ε) : InstanceAdmission (mind ε) := by
  let A := base.admission base_admitted hε
  refine {A with
    regular := regular hε
    drive_bounded_lipschitz := drive_regular ε
    presence_differentiable := fun r hr ↦
      (presence_deriv r hr).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := presence_derivative_regular
    attention_bounded_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩
    output_bounded_lipschitz := output_bounded_regular
    residue_growth := ?_
    presence_growth := presence_growth
    attention_lipschitz := LocallyLipschitz.const 1
    output_lipschitz := output_local
    attention_growth := ⟨1, by norm_num, fun z ↦ by
      change |(1:ℝ)| ≤ 1*(1+‖z.val‖); simp⟩
    output_growth := output_growth
    drive_nonnegative := fun u hu q hq v ↦ (drive_bounds hε.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ (drive_order hε).1 q v
    drive_attended := fun u _ v ↦ (drive_order hε).2.1 u v
    drive_magnitude_monotone := fun u hu q _ v w h ↦ (drive_order hε).2.2 u hu q v w h
    drive_magnitude_bounded := ?_
    drive_zero := fun _ ↦ by simp [mind, drive, Saturation.ratio]
    presence_nonnegative := presence_order.1
    presence_monotone := presence_order.2.1
    presence_zero := presence_order.2.2
    gain_positive := fun z hz ↦ lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
      (gain_bounds hε.le z hz).1
    gain_monotone := gain_mono hε.le
    attention_activity_monotone := fun _ _ _ _ ↦ le_rfl
    attention_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)
    output_activity_monotone := output_activity_mono
    output_value_monotone := output_value_mono}
  · obtain ⟨K, hK, hg⟩ := presence_growth
    refine ⟨ε*K, mul_nonneg hε.le hK, fun r hr ↦ ?_⟩
    have hb := hg r hr
    change ‖ε*presence r‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith
  · intro u hu q hq v b t
    refine ⟨1+3*ε, fun z ↦ ?_⟩
    have hb (w : Values) : |drive ε u q w| ≤ 1+3*ε := by
      have hd := drive_bounds hε.le hu hq w
      rw [abs_of_nonneg hd.1]
      exact hd.2
    simpa only [mind,drive] using hb v

def constantNoise (ε : ℝ) : ConstantInstanceNoise (mind ε) :=
  ⟨fun c j ↦ ε*base.loading c j, fun _ ↦ rfl⟩

def start : PhysicalState 3 2 Unit (Fin 2) := ⟨0, by constructor <;> intros <;> rfl⟩

theorem noise_every_coordinate {ε : ℝ} (hε : 0 < ε) (z : InstanceArguments 3 2 Unit (Fin 2)) :
    (∀ i, (mind ε).amplitude z (.inr (.inl i)) (source (.inr (.inl i))) = ε) ∧
    (∀ i j, (mind ε).amplitude z (.inl (i,j)) (source (.inl (i,j))) = ε) ∧
    (∀ i b, (mind ε).amplitude z (.inr (.inr (.inl (i,b,()))))
      (source (.inr (.inr (.inl (i,b,()))))) = ε) ∧ 0 < ε := by
  exact ⟨fun _ ↦ by simp [mind, RationalMind.toInstance, base],
    fun _ _ ↦ by simp [mind, RationalMind.toInstance, base],
    fun _ _ ↦ by simp [mind, RationalMind.toInstance, base], hε⟩

end
end MindFormal.A617Transaction.Symmetric
