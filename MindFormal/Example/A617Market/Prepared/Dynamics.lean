import MindFormal.Example.A617Market.Prepared.Actual
import MindFormal.Run.ScalarTargetComparison
import MindFormal.Tools.ReflectedLinear.Trace
import MindFormal.Tools.A617Market.StableIntegral

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A source-specific adapter, constructed below from the actual complete
experiment. It records primitive coefficients and literal causal inputs;
it includes no enclosure, successful endpoint or learned comparison. -/
structure RecordedPath (ε K : ℝ) where
  D : PhysicalCouplingData (11:ℝ) 4 2 Unit Unit
  data : D.data=(ReceiptTiming.mind ε).drift
  start : D.start=initial
  input : ∀ t ∈ Icc 0 (10:ℝ),
    D.world.input (D.coupledHistory false).val t=
      factoredInput ε (streamK K (Acquired.inputPast (D.coupledHistory false).val t)) (singleCue a)
  first : (D.coupledHistory false).val.val 0=(0,Sum.inl a)

def RecordedPath.state {ε K : ℝ} (R : RecordedPath ε K) : ℝ → MindState Content 2 Unit Unit :=
  (R.D.response R.D.coupledHistory).IccExtend R.D.horizon_nonneg

def RecordedPath.delivery {ε K : ℝ} (R : RecordedPath ε K) (t : ℝ) : Fin 2 → ℝ :=
  streamK K (Acquired.inputPast (R.D.coupledHistory false).val t)

def RecordedPath.pulse {ε K : ℝ} (R : RecordedPath ε K) : ℝ → Content → ℝ :=
  historyPulse (R.D.pause true) (R.D.coupledHistory true).val

def RecordedPath.drift {ε K : ℝ} (R : RecordedPath ε K) (t : ℝ) :=
  assembledDrift R.D.data (R.D.world.input (R.D.coupledHistory false).val t)
    (R.pulse t) (R.state t)

theorem RecordedPath.drift_integrable {ε K : ℝ} (R : RecordedPath ε K) :
    IntervalIntegrable R.drift volume 0 11 := (physical_response_spec R.D R.D.coupledHistory).2.2.choose

theorem RecordedPath.state_physical {ε K : ℝ} (R : RecordedPath ε K)
    {t : ℝ} (ht : t ∈ Icc 0 (11:ℝ)) : PhysicalMindState (R.state t) := by
  rw [show R.state t=R.D.response R.D.coupledHistory ⟨t,ht⟩ from
    Set.IccExtend_val R.D.horizon_nonneg (R.D.response R.D.coupledHistory) ⟨t,ht⟩]
  exact (physical_response_spec R.D R.D.coupledHistory).2.1 ⟨t,ht⟩

theorem RecordedPath.state_zero {ε K : ℝ} (R : RecordedPath ε K) : R.state 0=initial.val := by
  rw [show R.state 0=R.D.response R.D.coupledHistory ⟨0,by norm_num⟩ from
    Set.IccExtend_val R.D.horizon_nonneg (R.D.response R.D.coupledHistory) ⟨0,by norm_num⟩,
    (physical_response_spec R.D R.D.coupledHistory).1,R.start]

theorem RecordedPath.pulse_bounds {ε K : ℝ} (R : RecordedPath ε K) (t : ℝ) (i : Content) :
    0 ≤ R.pulse t i ∧ R.pulse t i ≤ 1 := by
  have h := historyPulse_binary (R.D.pause true) (R.D.coupledHistory true).val t i
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h | h <;> simp [RecordedPath.pulse,h]

theorem RecordedPath.drift_factored {ε K : ℝ} (R : RecordedPath ε K) (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 (10:ℝ)) :
    R.drift t=factoredDrift (ε,R.delivery t,singleCue a,R.pulse t,R.state t) := by
  unfold RecordedPath.drift
  rw [R.data,R.input t ht]
  exact factored_actual hε _ _ _ _ (R.state_physical ⟨ht.1,by linarith [ht.2]⟩)

theorem RecordedPath.delivery_fixed {ε K : ℝ} (R : RecordedPath ε K)
    {t : ℝ} (ht : t ∈ Ioc 0 (10:ℝ)) :
    R.delivery t=Acquired.comparisonDelivery K t := by
  have hp := Acquired.past_window_label ht.1.le ht.1 R.first
  have ht0 : max t 0=t := max_eq_left ht.1.le
  ext d
  dsimp [RecordedPath.delivery,streamK,deliveredReward,Acquired.comparisonDelivery]
  simp only [Acquired.inputPast,ht0,ht.2,ite_true] at hp ⊢
  rw [ite_eq_left hp]

variable {Ω : Type*} [MeasurableSpace Ω]

def recordedPath {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω)
    (hgood : (experiment hε hK hK1 G hG).own.data.toPhysicalNoiseData.Good ω) :
    RecordedPath ε K where
  D := actualFinite hε hK hK1 G hG ω
  data := rfl
  start := rfl
  first := first_slot hε hK hK1 G hG ω
  input := by
    intro t ht
    change (if (experiment hε hK hK1 G hG).own.data.toPhysicalNoiseData.Good ω
      then actualInput ε K (Acquired.inputPast
        ((actualFinite hε hK hK1 G hG ω).coupledHistory false).val t) else 0)=_
    rw [ite_eq_left hgood,input_factored]
    congr 1
    ext i
    simp [deliveredCue,Acquired.inputPast,max_eq_left ht.1,not_lt.mpr ht.2,singleCue]

end
end MindFormal.A617Market.Prepared
