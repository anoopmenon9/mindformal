import MindFormal.Example.A617Market.Prepared.Experiment
import MindFormal.Example.A617Market.Acquired.NativeMargins
import MindFormal.Example.ReceiptTiming.PathTube
import MindFormal.Example.A617Market.Acquired.StreamComparison
import MindFormal.Example.A617Market.Acquired.ActualPreparation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def actualFinite {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω) :=
  ((experiment hε hK hK1 G hG).supportHistory ω).toFinite ⟨11,by norm_num⟩

theorem actualFinite_state {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω)
    (t : HorizonTime (11:ℝ)) :
    ((experiment hε hK hK1 G hG).supportHistory ω).state t=
      (actualFinite hε hK hK1 G hG ω).response
        (actualFinite hε hK hK1 G hG ω).coupledHistory t := by
  rw [physicalGlobal_state_eq _ ⟨11,by norm_num⟩ t t.property]
  exact Set.IccExtend_val (by norm_num) _ t

theorem action_score (ε : ℝ) (s : PhysicalState 4 2 Unit Unit) (i : Content) :
    (mind ε).reads.scores false s i=Acquired.nativeO s.val i := by
  exact Acquired.action_score ε s i

theorem action_guard (ε : ℝ) (s : PhysicalState 4 2 Unit Unit) (i : Content) :
    (mind ε).reads.guards false s i=
      if i<2 then Acquired.nativeO s.val i-1/2 else -1 := by
  simp [PhysicalNativeReads.guards,physicalReadState,mind,ReceiptTiming.mind,
    RationalMind.toInstance,RationalMind.readMap,linearRead_apply,data,
    Fin.sum_univ_two,Acquired.nativeO]
  split_ifs <;> ring

theorem first_a {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω) :
    (((((experiment hε hK hK1 G hG).supportHistory ω).native 11 false).search 0).event)=
      some (0,a) := by
  let D := (experiment hε hK hK1 G hG).supportHistory ω
  let S := D.native 11 false
  have hr : S.release 0=0 := S.initial_release
  have hz : D.state 0=initial.val := experiment_initial hε hK hK1 G hG ω
  have hg (i : Content) : D.reads.guards false (D.realPath 0) i=
      if i<2 then Acquired.nativeO initial.val i-1/2 else -1 := by
    change (mind ε).reads.guards false (D.realPath 0) i=_
    rw [action_guard]
    change (if i<2 then Acquired.nativeO (D.state 0) i-1/2 else -1)=_
    rw [hz]
  have hs (i : Content) : D.reads.scores false (D.realPath 0) i=
      Acquired.nativeO initial.val i := by
    change (mind ε).reads.scores false (D.realPath 0) i=_
    rw [action_score]
    change Acquired.nativeO (D.state 0) i=_
    rw [hz]
  have he := qualified_release_priority (S.search 0) (by rw [hr]; norm_num) a
    (by rw [hr,hg]; norm_num [a,Acquired.nativeO,initial,ReceiptTiming.heldState,
      referenceState,mindActivity,mindValue,mainStart,b])
    (by
      intro j hj
      rw [hr,hg] at hj
      rw [hr,hs,hs]
      fin_cases j <;> (simp_all [a,b,Acquired.nativeO,initial,ReceiptTiming.heldState,
        referenceState,mindActivity,mindValue,mainStart] <;> norm_num at *))
    (by
      intro j hj heq
      rw [hr,hg] at hj
      rw [hr,hs,hs] at heq
      fin_cases j <;> (simp_all [a,b,Acquired.nativeO,initial,ReceiptTiming.heldState,
        referenceState,mindActivity,mindValue,mainStart] <;> norm_num at *))
  simpa only [hr] using he

theorem first_slot {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω) :
    ((actualFinite hε hK hK1 G hG ω).coupledHistory false).val.val 0=(0,Sum.inl a) :=
  ((experiment hε hK hK1 G hG).support_record_event_iff
    ⟨11,by norm_num⟩ false 0 ω 0 a).mpr (first_a hε hK hK1 G hG ω)

def streamK (K : ℝ) (p : ℝ × FiniteActionHistory Content) : Fin 2 → ℝ :=
  fun d ↦ if d=0 then deliveredReward K p else 1/100

theorem input_factored (ε K : ℝ) (p : ℝ × FiniteActionHistory Content) :
    actualInput ε K p=factoredInput ε (streamK K p) (deliveredCue p) := by
  ext i
  fin_cases i <;> simp [actualInput,factoredInput,streamK,deliveredCue,a,b]
  ring

theorem streamK_bound {K : ℝ} (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (p : ℝ × FiniteActionHistory Content) : ‖streamK K p‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro d
  rw [Real.norm_eq_abs]
  unfold streamK deliveredReward
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem streamU_bound (p : ℝ × FiniteActionHistory Content) : ‖deliveredCue p‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  simp only [Real.norm_eq_abs,deliveredCue]
  split_ifs <;> norm_num

theorem native_tube {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (v : ℝ → Fin 2 → ℝ) (hv : Continuous v)
    (hv0 : v 0=Acquired.comparisonStart (4/5))
    (href : reflectedForcing (by norm_num) mindFloor (Acquired.comparisonVelocity K v)
      (Acquired.comparisonVelocity_integrable K v hv) (ReceiptTiming.heldState v 0) 0=
      (⟨fun t ↦ ReceiptTiming.heldState v t,(ReceiptTiming.heldState_continuous v hv).comp continuous_subtype_val⟩ :
        C(HorizonTime (10:ℝ),MindState Content 2 Unit Unit))) :
    ∃ L : ℝ≥0,∀ (ε b : ℝ) (hε : 0 < ε), ε ≤ 1 → 0 ≤ b →
      ∀ (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω),
      (experiment hε hK hK1 G hG).own.data.toPhysicalNoiseData.Good ω →
      ‖(actualFinite hε hK hK1 G hG ω).driver‖ ≤ b →
      2*(10*(L*(ε+2*ε^2))+b)*Real.exp (2*L*10) < δ →
      ∀ t ∈ Icc 0 (10:ℝ),
        ‖((experiment hε hK hK1 G hG).supportHistory ω).state t-
          ReceiptTiming.heldState v t‖ < δ := by
  let y : C(HorizonTime (10:ℝ),MindState Content 2 Unit Unit) :=
    ⟨fun t ↦ ReceiptTiming.heldState v t,(ReceiptTiming.heldState_continuous v hv).comp continuous_subtype_val⟩
  let K₀ := Acquired.comparisonDelivery K
  have hK₀ (t : ℝ) : ‖K₀ t‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro d
    rw [Real.norm_eq_abs]
    dsimp [K₀,Acquired.comparisonDelivery]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  have hu : ‖singleCue a‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    simp only [singleCue,Real.norm_eq_abs]
    split_ifs <;> norm_num
  let g := fun t ↦ factoredDrift (0,K₀ t,singleCue a,0,y.IccExtend (by norm_num) t)
  have hge : EqOn g (Acquired.comparisonVelocity K v) (Icc 0 (10:ℝ)) := by
    intro t ht
    dsimp only [g]
    rw [show y.IccExtend (by norm_num) t=y ⟨t,ht⟩ from
      Set.IccExtend_val (by norm_num) y ⟨t,ht⟩]
    exact Acquired.comparisonVelocity_drift K v t
  have hg : IntervalIntegrable g volume 0 10 :=
    (Acquired.comparisonVelocity_integrable K v hv).congr (by
      intro t ht
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 10)] at ht
      exact (hge ⟨ht.1.le,ht.2⟩).symm)
  have hy0 : y ⟨0,by norm_num⟩=initial.val := by
    change ReceiptTiming.heldState v 0=ReceiptTiming.heldState (fun _ ↦ mainStart) 0
    simp only [ReceiptTiming.heldState,hv0]
    rfl
  have hy : reflectedForcing (by norm_num) mindFloor g hg initial.val 0=y := by
    rw [← hy0]
    exact (reflectedForcing_congr_on (by norm_num) mindFloor g (Acquired.comparisonVelocity K v)
      hg (Acquired.comparisonVelocity_integrable K v hv) (ReceiptTiming.heldState v 0) 0 hge).trans href
  obtain ⟨L,hL⟩ := path_tube_constant (by norm_num : (0:ℝ) ≤ 10) hδ (by norm_num : (0:ℝ) ≤ 1)
    y K₀ (fun _ ↦ singleCue a) (fun t _ ↦ hK₀ t) (fun _ _ ↦ hu)
  refine ⟨L,fun ε b hε hε1 hb G hG ω hgood hw hbudget t ht ↦ ?_⟩
  let D := actualFinite hε hK hK1 G hG ω
  let p := fun t ↦ Acquired.inputPast (D.coupledHistory false).val t
  let q := historyPulse (D.pause true) (D.coupledHistory true).val
  let x := D.response D.coupledHistory
  have hx := physical_response_spec D D.coupledHistory
  have hxf : PhysicalFixedSolution (by norm_num : (0:ℝ) ≤ 11) (ReceiptTiming.mind ε).drift
      (fun t ↦ factoredInput ε (streamK K (p t)) (deliveredCue (p t))) q initial.val D.driver x := by
    apply physical_input_congr (by change (0:ℝ) ≤ 11; norm_num)
      (ReceiptTiming.mind ε).drift _ _ _ _ _ _ hx
    intro t _
    change (if (experiment hε hK hK1 G hG).own.data.toPhysicalNoiseData.Good ω
      then actualInput ε K (p t) else 0)=_
    rw [ite_eq_left hgood]
    exact input_factored ε K (p t)
  let cut : HorizonTime (11:ℝ) := ⟨10,by norm_num⟩
  have hp := physicalSolution_prefix (by norm_num : (0:ℝ) ≤ 11) (ReceiptTiming.mind ε).drift
    (fun t ↦ factoredInput ε (streamK K (p t)) (deliveredCue (p t))) q
    initial.val D.driver x hxf cut
  have hwp : ‖prefixPath cut D.driver‖ ≤ b := by
    apply (ContinuousMap.norm_le _ hb).mpr
    intro s
    exact (D.driver.norm_coe_le_norm (prefixTime cut s)).trans hw
  have hpert : ∀ᵐ t : ℝ,∀ _ht : t ∈ Icc 0 (10:ℝ),
      ‖streamK K (p t)-K₀ t‖+‖deliveredCue (p t)-singleCue a‖ ≤ 0+2*ε^2 := by
    filter_upwards [volume.ae_ne (0:ℝ)] with s hs ht
    have hs0 : 0 < s := lt_of_le_of_ne ht.1 (Ne.symm hs)
    have htime : (p s).1=s := by simp [p,Acquired.inputPast,max_eq_left hs0.le]
    have hlabel := Acquired.past_window_label hs0.le hs0 (first_slot hε hK hK1 G hG ω)
    change ConditionalRoutes.windowLabel 0 0 a (p s).2 at hlabel
    have hreward : deliveredReward K (p s)=K := by
      simp only [deliveredReward,htime,ht.2,ite_true,hlabel]
    have hcue : deliveredCue (p s)=singleCue a := by
      ext i
      simp [deliveredCue,htime,not_lt.mpr ht.2,singleCue]
    have hks : streamK K (p s)=K₀ s := by ext d; simp [streamK,K₀,Acquired.comparisonDelivery,hreward]
    rw [hks,hcue,sub_self,sub_self,norm_zero,norm_zero]
    simpa only [zero_add] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg ε)
  have he := hL ε 0 b hε hε1 le_rfl hb (fun t ↦ streamK K (p t))
    (fun t ↦ deliveredCue (p t)) q initial.val (prefixPath cut D.driver) (prefixPath cut x) hp
    (fun s _ ↦ streamK_bound hK hK1 _) (fun s _ ↦ streamU_bound _)
    (fun s _ ↦ Acquired.historyPulse_norm D s) hpert initial.val hg hy hy0
    (by simp [hδ]) hwp (by simpa using hbudget) ⟨t,ht⟩
  rw [actualFinite_state hε hK hK1 G hG ω ⟨t,ht.1,by linarith [ht.2]⟩]
  exact he

end
end MindFormal.A617Market.Prepared
