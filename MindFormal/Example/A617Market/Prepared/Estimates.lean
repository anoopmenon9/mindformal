import MindFormal.Example.A617Market.Prepared.Reference

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

def relationError (ε b : ℝ) := 30*ε+b
def presenceError (ε b : ℝ) := 1000*ε+30*b
def valueError (ε b : ℝ) := 400*presenceError ε b+2*b

structure StopBounds {ε K : ℝ} (R : RecordedPath ε K) (T : ℝ) : Prop where
  relation : ∀ t ∈ Icc 0 T,∀ i j,|mindRelation (R.state t) i j| ≤ 1/100
  activity : ∀ t ∈ Icc 0 T,∀ i,0 ≤ mindActivity (R.state t) i ∧ mindActivity (R.state t) i ≤ 1
  trace : ∀ t ∈ Icc 0 T,∀ i,0 ≤ mindTrace (R.state t) i () ∧ mindTrace (R.state t) i () ≤ 1
  value : ∀ t ∈ Icc 0 T,∀ i d,|mindValue (R.state t) i d ()| ≤ 3

def NoiseBound {ε K : ℝ} (R : RecordedPath ε K) (b : ℝ) :=
  ∀ t ∈ Icc 0 (10:ℝ),∀ c,|R.noise t c| ≤ b

theorem RecordedPath.relation_estimate {ε K b T : ℝ} (R : RecordedPath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/100)
    (hK : 0 ≤ K) (hK1 : K ≤ 1) (hT : T ∈ Icc 0 (10:ℝ))
    (box : StopBounds R T) (noise : NoiseBound R b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i j : Content) :
    |mindRelation (R.state t) i j| ≤ relationError ε b := by
  have ht10 : t ∈ Icc 0 (10:ℝ) := ⟨ht.1,ht.2.trans hT.2⟩
  have eqn := R.coordinate_equation (.inl (i,j)) rfl ⟨ht.1,by linarith [ht10.2]⟩
  have hforce (s : ℝ) (hs : s ∈ Icc 0 t) : |R.drift s (.inl (i,j))| ≤ 3*ε := by
    have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    rw [R.drift_factored hε ⟨hs.1,by linarith [hsT.2,hT.2]⟩]
    exact complete_relation_bound hε hε1 _ _ _ _
      (R.input_bounds hε.le (by linarith) hK hK1 s).1 (R.pulse_bounds s)
      (box.activity s hsT) (box.trace s hsT) (box.relation s hsT) i j
  have hi := R.coordinate_integrable (.inl (i,j)) ⟨ht.1,by linarith [ht10.2]⟩
  have hint : |∫ s in (0:ℝ)..t,R.drift s (.inl (i,j))| ≤ t*(3*ε) := by
    calc
      _ ≤ ∫ s in (0:ℝ)..t,|R.drift s (.inl (i,j))| :=
        intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _s in (0:ℝ)..t,3*ε :=
        intervalIntegral.integral_mono_on ht.1 hi.norm intervalIntegrable_const hforce
      _ = _ := by simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hz : initial.val (.inl (i,j))=0 := rfl
  change |R.state t (.inl (i,j))| ≤ _
  rw [eqn,hz,zero_add]
  have hh := (abs_add_le _ _).trans (add_le_add hint (noise t ht10 (.inl (i,j))))
  dsimp only [relationError]
  nlinarith [ht10.2]

theorem RecordedPath.target_factored {ε K : ℝ} (R : RecordedPath ε K) (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 (10:ℝ)) (i : Content) :
    R.D.scalarTarget R.D.coupledHistory i t=
      normalizedTarget 1 (1/10) (assembledInputs (factoredData ε (R.delivery t))
        (factoredInput ε (R.delivery t) (singleCue a)) (R.pulse t) (R.state t)) i := by
  have hh := congrFun (R.drift_factored hε ht) (.inr (.inl i))
  have hν : R.D.data.activity.ν=1 := by
    rw [R.data]
    norm_num [ReceiptTiming.mind,EquationInstance.drift,RationalMind.toInstance,ReceiptTiming.data]
  change R.D.data.activity.ν*(R.D.scalarTarget R.D.coupledHistory i t-
      mindActivity (R.state t) i)=
    (factoredData ε (R.delivery t)).activity.ν*(normalizedTarget
      (factoredData ε (R.delivery t)).activity.σ (factoredData ε (R.delivery t)).activity.g
      (assembledInputs _ _ _ _) i-mindActivity (R.state t) i) at hh
  norm_num only [hν,factoredData,ReceiptTiming.mind,EquationInstance.drift,
    RationalMind.toInstance,ReceiptTiming.data,Rat.cast_one,Rat.cast_div,
    Rat.cast_ofNat,one_mul] at hh
  change R.D.scalarTarget R.D.coupledHistory i t-mindActivity (R.state t) i=
    normalizedTarget 1 (1/10) (assembledInputs (factoredData ε (R.delivery t))
      (factoredInput ε (R.delivery t) (singleCue a)) (R.pulse t) (R.state t)) i-
        mindActivity (R.state t) i at hh
  linarith

theorem RecordedPath.target_estimate {ε K b T : ℝ} (R : RecordedPath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/100)
    (hK : 0 ≤ K) (hK1 : K ≤ 1) (hT : T ∈ Icc 0 (10:ℝ))
    (box : StopBounds R T) (noise : NoiseBound R b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Content) :
    |R.D.scalarTarget R.D.coupledHistory i t-referencePresence i| ≤ 512*ε+16*b := by
  rw [R.target_factored hε ⟨ht.1,ht.2.trans hT.2⟩]
  have hu := R.input_bounds hε.le (by linarith) hK hK1 t
  have hh := complete_target_bound hε.le _ _ _ _ hu.1 hu.2 (R.pulse_bounds t)
    (box.activity t ht) (box.trace t ht)
    (fun i j ↦ R.relation_estimate hε hε1 hK hK1 hT box noise ht i j) i
  dsimp only [relationError] at hh
  linarith

theorem constant_scalar_dynamics {H c : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c) :
    ScalarDynamics hH (ContinuousMap.const _ c) 0 (fun _ ↦ 0) := by
  refine ⟨intervalIntegrable_const,⟨0,by simp,monotone_const,?_,?_⟩,fun _ ↦ hc⟩
  · intro a b _ _
    rfl
  · intro t
    simp

theorem RecordedPath.activity_estimate {ε K b T : ℝ} (R : RecordedPath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/100) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hK1 : K ≤ 1) (hT : T ∈ Icc 0 (10:ℝ))
    (box : StopBounds R T) (noise : NoiseBound R b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Content) :
    |mindActivity (R.state t) i-referencePresence i| ≤ presenceError ε b := by
  let x := pathCoordinate (R.D.response R.D.coupledHistory) (.inr (.inl i))
  let w := pathCoordinate R.D.driver (.inr (.inl i))
  let y : C(HorizonTime (11:ℝ),ℝ) := ContinuousMap.const _ (referencePresence i)
  have hν : R.D.data.activity.ν=1 := by
    rw [R.data]
    norm_num [ReceiptTiming.mind,EquationInstance.drift,RationalMind.toInstance,ReceiptTiming.data]
  have hh := ReflectedLinear.target_comparison R.D.horizon_nonneg
    (ν:=1) (by norm_num) x y w _ (fun _ ↦ 0)
    (R.D.scalarTarget R.D.coupledHistory i) (fun _ ↦ referencePresence i)
    (physical_scalar_dynamics R.D R.D.coupledHistory i)
    (constant_scalar_dynamics R.D.horizon_nonneg (referencePresence_bounds i).1)
    (by
      intro s
      rw [hν,show (pathCoordinate (R.D.response R.D.coupledHistory)
        (.inr (.inl i))).IccExtend R.D.horizon_nonneg s=x s from
          Set.IccExtend_val R.D.horizon_nonneg
            (pathCoordinate (R.D.response R.D.coupledHistory) (.inr (.inl i))) s])
    (by intro s; simp [y]) (by positivity : 0 ≤ 512*ε+16*b) hb
    (by
      change mindActivity (R.D.response R.D.coupledHistory ⟨0,by norm_num⟩) i=referencePresence i
      rw [(physical_response_spec R.D R.D.coupledHistory).1,R.start]
      rfl)
    ⟨t,ht.1,by linarith [ht.2,hT.2]⟩
    (by
      intro s hs
      have hst : (s:ℝ) ≤ t := hs
      exact R.target_estimate hε hε1 hK hK1 hT box noise ⟨s.property.1,hst.trans ht.2⟩ i)
    (by
      intro s hs
      have hst : (s:ℝ) ≤ t := hs
      change |R.D.driver s (.inr (.inl i))-R.D.driver ⟨0,by norm_num⟩ (.inr (.inl i))| ≤ b
      rw [R.D.driver_zero,Pi.zero_apply,sub_zero]
      rw [← Set.IccExtend_val R.D.horizon_nonneg R.D.driver s]
      exact noise s ⟨s.property.1,hst.trans (ht.2.trans hT.2)⟩ _)
  change |mindActivity (R.D.response R.D.coupledHistory ⟨t,ht.1,by linarith [ht.2,hT.2]⟩) i-
    referencePresence i| ≤ 512*ε+16*b+2*b at hh
  rw [← Set.IccExtend_val R.D.horizon_nonneg (R.D.response R.D.coupledHistory)
    ⟨t,ht.1,by linarith [ht.2,hT.2]⟩] at hh
  exact hh.trans (by dsimp only [presenceError]; nlinarith)

theorem RecordedPath.trace_estimate {ε K b T : ℝ} (R : RecordedPath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/100) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hK1 : K ≤ 1) (hT : T ∈ Icc 0 (10:ℝ))
    (box : StopBounds R T) (noise : NoiseBound R b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Content) :
    |mindTrace (R.state t) i ()-referencePresence i| ≤ presenceError ε b := by
  have hh := ReflectedLinear.trace_enclosure (a:=0) (b:=t) (c:=referencePresence i)
    (x0:=referencePresence i) (d:=presenceError ε b) ht.1
    (fun s ↦ mindTrace (R.state s) i ()) (fun s ↦ mindActivity (R.state s) i)
    ((continuous_apply _).comp R.state_continuous).continuousOn
    (fun s hs ↦ R.trace_derivative ⟨hs.1,by linarith [hs.2,ht.2,hT.2]⟩ i)
    (by
      intro s hs
      simpa only [ReflectedLinear.settlingActivity,sub_self,zero_mul,add_zero] using
        R.activity_estimate hε hε1 hb hK hK1 hT box noise ⟨hs.1.le,hs.2.le.trans ht.2⟩ i)
  have hz : mindTrace (R.state 0) i ()=referencePresence i := by rw [R.state_zero]; rfl
  simp only [hz,ReflectedLinear.settlingTrace,sub_self,zero_mul,add_zero,sub_zero] at hh
  exact hh.trans (by
    have he := (Real.exp_pos (-t)).le
    have hp : 0 ≤ presenceError ε b := by dsimp only [presenceError]; positivity
    nlinarith)

end
end MindFormal.A617Market.Prepared
