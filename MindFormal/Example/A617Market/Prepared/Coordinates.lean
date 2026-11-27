import MindFormal.Example.A617Market.Prepared.Dynamics
import MindFormal.Example.A617Market.Prepared.ValueCoefficients

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

def RecordedPath.noise {ε K : ℝ} (R : RecordedPath ε K) :
    ℝ → MindState Content 2 Unit Unit := R.D.driver.IccExtend R.D.horizon_nonneg

theorem RecordedPath.state_continuous {ε K : ℝ} (R : RecordedPath ε K) :
    Continuous R.state := ((R.D.response R.D.coupledHistory).IccExtend R.D.horizon_nonneg).continuous

theorem RecordedPath.noise_continuous {ε K : ℝ} (R : RecordedPath ε K) :
    Continuous R.noise := (R.D.driver.IccExtend R.D.horizon_nonneg).continuous

theorem RecordedPath.noise_zero {ε K : ℝ} (R : RecordedPath ε K) : R.noise 0=0 := by
  exact (Set.IccExtend_val R.D.horizon_nonneg R.D.driver ⟨0,by norm_num⟩).trans R.D.driver_zero

theorem RecordedPath.coordinate_integrable {ε K : ℝ} (R : RecordedPath ε K)
    (c : Coord) {t : ℝ} (ht : t ∈ Icc 0 (11:ℝ)) :
    IntervalIntegrable (fun s ↦ R.drift s c) volume 0 t := by
  let p : MindState Content 2 Unit Unit →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have hi := R.drift_integrable.mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le (by norm_num : (0:ℝ) ≤ 11)]
    exact Icc_subset_Icc le_rfl ht.2)
  exact ⟨p.integrable_comp hi.1,p.integrable_comp hi.2⟩

theorem RecordedPath.coordinate_equation {ε K : ℝ} (R : RecordedPath ε K)
    (c : Coord) (hc : mindFloor c=false) {t : ℝ} (ht : t ∈ Icc 0 (11:ℝ)) :
    R.state t c=initial.val c+(∫ s in (0:ℝ)..t,R.drift s c)+R.noise t c := by
  have hh := physical_response_coordinate R.D R.D.coupledHistory ⟨t,ht⟩ c
  rw [R.start,hc] at hh
  simp only [Bool.false_eq_true,ite_false,add_zero] at hh
  rw [show R.state t=R.D.response R.D.coupledHistory ⟨t,ht⟩ from
    Set.IccExtend_val R.D.horizon_nonneg _ ⟨t,ht⟩,
    show R.noise t=R.D.driver ⟨t,ht⟩ from
      Set.IccExtend_val R.D.horizon_nonneg _ ⟨t,ht⟩]
  exact hh

theorem RecordedPath.delivery_bounds {ε K : ℝ} (R : RecordedPath ε K)
    (hK : 0 ≤ K) (hK1 : K ≤ 1) (t : ℝ) (d : Fin 2) :
    0 ≤ R.delivery t d ∧ R.delivery t d ≤ 1 := by
  dsimp [RecordedPath.delivery,streamK,deliveredReward]
  split_ifs <;> constructor <;> linarith

theorem RecordedPath.input_bounds {ε K : ℝ} (R : RecordedPath ε K)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K) (hK1 : K ≤ 1) (t : ℝ) :
    (∀ i,0 ≤ factoredInput ε (R.delivery t) (singleCue a) i ∧
      factoredInput ε (R.delivery t) (singleCue a) i ≤ 1) ∧
    (∀ i,|factoredInput ε (R.delivery t) (singleCue a) i-singleCue a i| ≤ ε) := by
  have hd := R.delivery_bounds hK hK1 t
  constructor
  · intro i
    fin_cases i <;> norm_num [factoredInput,singleCue,a]
    · exact ⟨mul_nonneg hε (hd 0).1,(mul_le_mul_of_nonneg_left (hd 0).2 hε).trans (by simpa using hε1)⟩
    · exact ⟨mul_nonneg hε (hd 1).1,(mul_le_mul_of_nonneg_left (hd 1).2 hε).trans (by simpa using hε1)⟩
  · intro i
    fin_cases i <;> norm_num [factoredInput,singleCue,a]
    · exact hε
    · exact hε
    · rw [abs_of_nonneg hε,abs_of_nonneg (hd 0).1]
      nlinarith [(hd 0).2]
    · rw [abs_of_nonneg hε,abs_of_nonneg (hd 1).1]
      nlinarith [(hd 1).2]

theorem RecordedPath.trace_derivative {ε K : ℝ} (R : RecordedPath ε K)
    {t : ℝ} (ht : t ∈ Ioo 0 (11:ℝ)) (i : Content) :
    HasDerivAt (fun s ↦ mindTrace (R.state s) i ())
      (mindActivity (R.state t) i-mindTrace (R.state t) i ()) t := by
  have hh := (assembledSolution_trace_properties R.D.data R.D.horizon_nonneg
    (R.D.world.input (R.D.coupledHistory false).val) R.pulse R.D.start.val R.D.driver
    (R.D.response R.D.coupledHistory) R.drift_integrable
    (physical_response_reflected R.D R.D.coupledHistory) R.D.driver_trace
    R.D.rate_nonneg R.D.start.property.2 ⟨t,ht.1.le,ht.2.le⟩ i ()).2
  have hrate : R.D.data.rate ()=1 := by
    rw [R.data]
    norm_num [ReceiptTiming.mind,EquationInstance.drift,RationalMind.toInstance,ReceiptTiming.data]
  rw [hrate,one_mul] at hh
  have hstate : R.D.response R.D.coupledHistory ⟨t,ht.1.le,ht.2.le⟩=R.state t :=
    (Set.IccExtend_val R.D.horizon_nonneg _ ⟨t,ht.1.le,ht.2.le⟩).symm
  rw [hstate] at hh
  exact hh.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end
end MindFormal.A617Market.Prepared
