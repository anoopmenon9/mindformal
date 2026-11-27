import MindFormal.Example.A595Carried.SourceGain
import MindFormal.Example.A595Carried.SourceReads
import MindFormal.Run.A641Practice.ShortNative
import MindFormal.Run.A641Practice.FiniteActivity
import MindFormal.Tools.ReceiptTiming.IntegralGronwall

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
abbrev Coord := CoordinateIndex (Fin 6) 2 Unit Unit
abbrev State := MindState (Fin 6) 2 Unit Unit
abbrev Values := Fin 2 → Unit → ℝ

/-- RD7.5's rational fields, with the original 54 independent sources. -/
def data : RationalMind 6 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 10
  σ := 1
  g := 1/100
  β := 1/2
  η := ![1,2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 10
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if i=(if b=0 then 4 else 5) then 1 else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {4,5}
  attentionActivity := 1
  attentionValue := fun b _ ↦ if b=0 then 1 else -1
  outputActivity := 1
  outputValue := fun b _ ↦ if b=0 then 1 else -1
  outputs := fun i ↦ decide (i=0 ∨ i=1 ∨ i=3)
  awarenessBar := 1/5
  attentionBar := 1/5
  actionBar := 1/4
  pause := fun c ↦ if c then 1/10 else 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by
  constructor <;> (try dsimp only [data]) <;> decide +kernel

/-- Replace the primitive drive only. The exact page formula is RD7.5. -/
def pageDrive (I : EquationInstance 6 2 Unit Unit Coord) (ε : ℝ) : EquationInstance 6 2 Unit Unit Coord :=
  {I with drive := PageFamily.drive ε}

theorem page_drive_admission (I : EquationInstance 6 2 Unit Unit Coord)
    (A : InstanceAdmission I) {ε : ℝ} (hε : 0<ε) :
    InstanceAdmission (pageDrive I ε) := by
  have hgrowth : ∃ K : ℝ,0≤ K ∧ ∀ u,0≤ u → ∀ q∈({0,1}:Set ℝ),∀ v,
      |PageFamily.drive ε u q v|≤ K*(1+u+‖v‖) := by
    refine ⟨1+3*ε,by positivity,fun u hu q hq v ↦ ?_⟩
    have hb := PageFamily.drive_bounds hε.le hu hq v
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v]
  refine {A with
    regular := {A.regular with
      drive := fun q _ ↦ PageFamily.drive_branch_regular ε q
      drive_growth := hgrowth}
    drive_bounded_lipschitz := PageFamily.drive_regular ε
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (PageFamily.drive_bounds hε.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ PageFamily.drive_input_mono hε.le q v
    drive_attended := ?_
    drive_magnitude_monotone := fun u hu q _ v w h ↦ PageFamily.drive_magnitude_mono hε.le hu q v w h
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [pageDrive,PageFamily.drive_zero_input]}
  · intro u _ v
    have hh := PageFamily.drive_focus ε u 0 1 v
    change PageFamily.drive ε u 0 v< PageFamily.drive ε u 1 v
    linarith
  · intro u hu q hq v b t
    dsimp only [pageDrive]
    have hall (w : Values) : |PageFamily.drive ε u q w| ≤ u+3*ε := by
      have hb := PageFamily.drive_bounds hε.le hu hq w
      exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩
    exact ⟨u+3*ε,fun _ ↦ hall _⟩

def presence (ε : ℝ) (r : Unit → ℝ) : ℝ := ε*PageFamily.presence true r

theorem presence_deriv (ε : ℝ) (r : Unit → ℝ) (hr : 0≤ r) :
    HasFDerivAt (presence ε)
      (ε • ((1/(1+r ())^2) • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ))) r := by
  convert (PageFamily.presence_deriv true r hr).const_mul ε using 1 <;> rfl

theorem presence_fderiv (ε : ℝ) (r : Unit → ℝ) (hr : 0≤ r) :
    fderivWithin ℝ (presence ε) {r | 0≤ r} r=
      ε • fderivWithin ℝ (PageFamily.presence true) {r | 0≤ r} r := by
  rw [(presence_deriv ε r hr).hasFDerivWithinAt.fderivWithin
    (orthant_uniqueDiffOn Unit r hr)]
  rw [PageFamily.presence_fderiv true r hr]
  rfl

/-- Scaling the saturating presence preserves every primitive admission
condition. Its canonical derivative is the derivative of that same formula. -/
def scaledPresence (I : EquationInstance 6 2 Unit Unit Coord) (ε : ℝ) : EquationInstance 6 2 Unit Unit Coord :=
  {I with presence := presence ε}

theorem scaled_presence_admission (I : EquationInstance 6 2 Unit Unit Coord)
    (A : InstanceAdmission I) {ε : ℝ} (hε : 0<ε) :
    InstanceAdmission (scaledPresence I ε) := by
  have hreg : LipschitzOnBalls (presence ε) {r | 0≤ r} := by
    intro R hR
    refine ⟨‖ε‖₊*1,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    change |ε*PageFamily.presence true r-ε*PageFamily.presence true s|≤ _
    rw [← mul_sub,abs_mul]
    simpa only [Real.dist_eq,NNReal.coe_mul,NNReal.coe_one,mul_one,one_mul,coe_nnnorm,Real.norm_eq_abs]
      using mul_le_mul_of_nonneg_left
        ((PageFamily.presence_lipschitz true).dist_le_mul r hr.1 s hs.1) (abs_nonneg ε)
  have hder : LipschitzOnBalls (fderivWithin ℝ (presence ε) {r | 0≤ r}) {r | 0≤ r} := by
    intro R hR
    obtain ⟨K,hK⟩ := PageFamily.presence_derivative_regular true R hR
    refine ⟨‖ε‖₊*K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [presence_fderiv ε x hx.1,presence_fderiv ε y hy.1,dist_smul₀]
    simpa only [NNReal.coe_mul,coe_nnnorm,mul_assoc] using
      mul_le_mul_of_nonneg_left (hK.dist_le_mul x hx y hy) (norm_nonneg ε)
  have hgrowth : PrimitiveGrowth (presence ε) {r | 0≤ r} := by
    refine ⟨ε,hε.le,fun r hr ↦ ?_⟩
    have hb := Saturation.ratio_bounds (hr ())
    change |ε*Saturation.ratio (r ())|≤ε*(1+‖r‖)
    rw [abs_of_nonneg (mul_nonneg hε.le hb.1)]
    nlinarith [norm_nonneg r]
  exact {A with
    regular := {A.regular with presence := hreg}
    presence_differentiable := fun r hr ↦ (presence_deriv ε r hr).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := hder
    presence_growth := hgrowth
    presence_nonnegative := fun r hr ↦ mul_nonneg hε.le ((PageFamily.presence_order true).1 r hr)
    presence_monotone := fun r hr s hs h ↦ mul_le_mul_of_nonneg_left
      ((PageFamily.presence_order true).2.1 hr hs h) hε.le
    presence_zero := by simp [scaledPresence,presence,PageFamily.presence,Saturation.ratio]}

def mind (ε noise : ℝ) : EquationInstance 6 2 Unit Unit Coord :=
  A595Carried.Source.withOutput
    (A595Carried.Source.withAttention
      (A595Carried.Source.withGain
        (scaledPresence (pageDrive (data.toInstance data_admissible noise) ε) ε) 0 1)
        (1/20)) (1/20)

theorem admitted {ε noise : ℝ} (hε : 0<ε) (hn : 0< noise) :
    InstanceAdmission (mind ε noise) := by
  exact A595Carried.Source.withOutput_admitted _
    (A595Carried.Source.withAttention_admitted _
      (A595Carried.Source.withGain_admitted _
        (scaled_presence_admission _
          (page_drive_admission _ (data.admission data_admissible hn) hε) hε)
        (by norm_num) (by norm_num)) (by norm_num)) (by norm_num)

end
end MindFormal.A641Practice.Preparation
