import MindFormal.Example.A617Market.Acquired.ComparisonReference
import MindFormal.Example.ReceiptTiming.Experiment
import MindFormal.Example.ReceiptTiming.SharedNoise
import MindFormal.Example.ReceiptTiming.NativeTube

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Q0's positive action threshold, with the same complete active drift. -/
def mind (ε : ℝ) : EquationInstance 4 2 Unit Unit Source :=
  { ReceiptTiming.mind ε with reads := { (ReceiptTiming.mind ε).reads with actionBar := 1/2 } }

theorem admission {ε : ℝ} (hε : 0 < ε) : InstanceAdmission (mind ε) :=
  { ReceiptTiming.admission hε with }

def constantNoise (ε : ℝ) : ConstantInstanceNoise (mind ε) :=
  ⟨(ReceiptTiming.constantNoise ε).matrix,fun _ ↦ rfl⟩

def initial : PhysicalState 4 2 Unit Unit :=
  ⟨ReceiptTiming.heldState (fun _ : ℝ ↦ ReceiptTiming.mainStart) 0,by
    constructor
    · intro i; simp [ReceiptTiming.heldState,referenceState,mindActivity]; split_ifs <;> norm_num
    · intro i l; simp [ReceiptTiming.heldState,referenceState,mindTrace]; split_ifs <;> norm_num⟩

def deliveredReward (K : ℝ) (p : ℝ × FiniteActionHistory Content) : ℝ :=
  if p.1 ≤ 10 then (if ConditionalRoutes.windowLabel 0 0 a p.2 then K else 0)
  else if ConditionalRoutes.windowLabel 10 10 a p.2 then 1/2
  else if ConditionalRoutes.windowLabel 10 10 b p.2 then 1/4 else 0

def deliveredCue (p : ℝ × FiniteActionHistory Content) (i : Content) : ℝ :=
  if 10 < p.1 ∧ ConditionalRoutes.windowLabel 10 10 b p.2 then
    (if i=b then 1 else 0) else if i=a then 1 else 0

theorem deliveredReward_measurable (K : ℝ) : Measurable (deliveredReward K) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (Measurable.ite ((ConditionalRoutes.windowLabel_measurable 0 0 a).preimage measurable_snd)
      measurable_const measurable_const)
    (Measurable.ite ((ConditionalRoutes.windowLabel_measurable 10 10 a).preimage measurable_snd)
      measurable_const (Measurable.ite
        ((ConditionalRoutes.windowLabel_measurable 10 10 b).preimage measurable_snd)
          measurable_const measurable_const))

theorem deliveredCue_measurable (i : Content) : Measurable (fun p ↦ deliveredCue p i) :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    ((ConditionalRoutes.windowLabel_measurable 10 10 b).preimage measurable_snd))
      measurable_const measurable_const

def actualInput (ε K : ℝ) (p : ℝ × FiniteActionHistory Content) (i : Content) : ℝ :=
  if i=2 then ε*deliveredReward K p
  else if i=3 then ε/100 else deliveredCue p i

theorem actualInput_measurable (ε K : ℝ) : Measurable (actualInput ε K) := by
  apply Measurable.of_eval
  intro i
  unfold actualInput
  split_ifs
  · exact measurable_const.mul (deliveredReward_measurable K)
  · exact measurable_const
  · exact deliveredCue_measurable i

theorem actualInput_bounds {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (p : ℝ × FiniteActionHistory Content) (i : Content) :
    0 ≤ actualInput ε K p i ∧ actualInput ε K p i ≤ 2+ε := by
  unfold actualInput deliveredReward deliveredCue
  split_ifs <;> constructor <;> nlinarith [mul_nonneg hε.le hK,
    mul_nonneg hε.le (sub_nonneg.mpr hK1)]

variable {Ω : Type*} [MeasurableSpace Ω]

def world {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (G : EquationGround Ω Source) : ConstructedWorld (mind ε) G :=
  boundedHistoryWorld (mind ε) G rfl (actualInput ε K) (actualInput_measurable ε K)
    (2+ε) (by positivity) (actualInput_bounds hε hK hK1)

def experiment {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) :
    StateExperiment Ω 4 2 Unit Unit Source where
  mind := mind ε
  admission := admission hε
  ground := G
  completed := hG
  world := world hε hK hK1 G
  start := ⟨fun _ ↦ initial,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 11
  radius := 1
  radius_pos := by norm_num
  inputBound := ⟨2+ε,by positivity⟩
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ ε
  bound_pos := fun _ ↦ hε
  amp_bound := fun c _ _ _ _ ↦ loading_sq ε c

theorem experiment_initial {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω) :
    ((experiment hε hK hK1 G hG).supportHistory ω).state 0=initial.val :=
  physicalGlobal_state_zero _

end
end MindFormal.A617Market.Prepared
