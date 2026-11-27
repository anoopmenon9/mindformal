import MindFormal.Example.A595Carried.ActiveResponse
import MindFormal.Run.A595Carried.PreActBand

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem scoreMap_change (s z : State) : |scoreMap s-scoreMap z|≤4*‖s-z‖ := by
  have hx := norm_le_pi_norm (s-z) (.inr (.inl 1))
  have hv := norm_le_pi_norm (s-z) (.inr (.inr (.inl (1,0,()))))
  have hw := norm_le_pi_norm (s-z) (.inr (.inr (.inl (1,1,()))))
  change |s (.inr (.inl 1))-z (.inr (.inl 1))|≤‖s-z‖ at hx
  change |s (.inr (.inr (.inl (1,0,()))))-z (.inr (.inr (.inl (1,0,()))))|≤‖s-z‖ at hv
  change |s (.inr (.inr (.inl (1,1,()))))-z (.inr (.inr (.inl (1,1,()))))|≤‖s-z‖ at hw
  have hn := norm_nonneg (s-z)
  change |(s (.inr (.inl 1))+2*s (.inr (.inr (.inl (1,0,()))))-
      s (.inr (.inr (.inl (1,1,())))))-
    (z (.inr (.inl 1))+2*z (.inr (.inr (.inl (1,0,()))))-
      z (.inr (.inr (.inl (1,1,())))))|≤_
  rw [abs_le] at hx hv hw ⊢
  constructor <;> linarith [hx.1,hx.2,hv.1,hv.2,hw.1,hw.2]

theorem output_eq (ε ω : ℝ) (s : PhysicalState 3 2 Unit Unit) :
    (mind ε ω).reads.output (physicalReadState 1 s)=scoreMap s.val := by
  norm_num [mind,Source.withDrive,Source.withGain,Source.withAttention,data,
    Nonidentification.data,RationalMind.toInstance,RationalMind.readMap,
    linearRead_apply,physicalReadState,scoreMap,Fin.sum_univ_succ,mindActivity,mindValue]
  ring

theorem action_guard_eq (ε ω : ℝ) (s : PhysicalState 3 2 Unit Unit) :
    (mind ε ω).reads.guards false s 1=scoreMap s.val-ω := by
  change (if decide ((1:Fin 3)=1) then
    (mind ε ω).reads.output (physicalReadState 1 s)-ω else -1)=_
  simp only [decide_true,ite_true,output_eq]

theorem off_action (ε ω : ℝ) (s : PhysicalState 3 2 Unit Unit) (j : Fin 3) (hj : j≠1) :
    (mind ε ω).reads.guards false s j<0 := by
  change (if decide (j=1) then _ else (-1:ℝ))<0
  simp [hj]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε) (ω : ℝ) (z : Ω)

def actEvent : Set Ω := ConditionalRoutes.answerEvent (experiment B hB ε ω hε)
  horizon 0 horizon 1

theorem actEvent_measurable : MeasurableSet (actEvent B hB hε ω) :=
  ConditionalRoutes.answerEvent_measurable _ _ _ _ _

theorem response_score_error
    (hz : (experiment B hB ε ω hε).own.data.toPhysicalNoiseData.Good z)
    (hw : ∀ t : HorizonTime (horizon:ℝ),
      ‖(((experiment B hB ε ω hε).supportHistory z).toFinite horizon).driver t‖≤allowance)
    {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    |scoreMap (((((experiment B hB ε ω hε).supportHistory z).toFinite horizon).flow.path
      (preActClocks 2)).IccExtend horizon.coe_nonneg t).val-referenceScore t| ≤ scoreError := by
  rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem horizon.coe_nonneg _ ht]
  change |scoreMap (response B hB hε ω z ⟨t,ht⟩)-scoreMap (referencePath t)| ≤ scoreError
  rw [show referencePath t=reference.path ⟨t,ht⟩ from
    Set.IccExtend_val horizon.coe_nonneg reference.path ⟨t,ht⟩]
  exact (scoreMap_change _ _).trans
    (mul_le_mul_of_nonneg_left (response_corridor B hB hε ω z hz hw ⟨t,ht⟩) (by norm_num))

/-- The original coupled IV/V records, not an ideal step response, satisfy
the endpoint band on the full original-noise corridor. -/
theorem native_endpoint_band
    (hz : (experiment B hB ε ω hε).own.data.toPhysicalNoiseData.Good z)
    (hw : ∀ t : HorizonTime (horizon:ℝ),
      ‖(((experiment B hB ε ω hε).supportHistory z).toFinite horizon).driver t‖≤allowance) :
    (ω≤referenceScore horizon-scoreError → z∈actEvent B hB hε ω) ∧
      (z∈actEvent B hB hε ω → ω≤referenceScore horizon+scoreError) := by
  let G := (experiment B hB ε ω hε).supportHistory z
  let D := G.toFinite horizon
  have hfocus : ((D.flow.schedule D.coupledHistory true).search 0).event=some (0,2) := by
    change G.finiteEvent horizon true 0=some (0,2)
    rw [← physicalGlobal_native_event]
    exact initial_focus B hB hε ω z horizon horizon.coe_nonneg
  have hp : (horizon:ℝ)≤D.flow.pause true := by
    change (horizon:ℝ)≤(mind ε ω).pause true
    norm_num [horizon,mind,Source.withDrive,Source.withGain,Source.withAttention,
      data,Nonidentification.data,RationalMind.toInstance]
  have hb := preAct_endpoint_band D.flow D.coupledHistory (physical_coupled_history_spec D)
    2 1 hfocus hp (fun s ↦ scoreMap s.val) referenceScore ω scoreError
    (action_guard_eq ε ω) (off_action ε ω) reference_score_monotone.monotoneOn
    (fun t ht ↦ response_score_error B hB hε ω z hz hw ht)
  constructor
  · intro hbar
    obtain ⟨t,ht⟩ := hb.1 hbar
    have he : ((G.native horizon false).search 0).event=some (t,1) := by
      rw [physicalGlobal_native_event]
      exact ht
    have hat := ((G.native horizon false).search 0).attained t 1 he
    have ht0 : 0≤t := by simpa only [(G.native horizon false).initial_release] using hat.1
    exact (ConditionalRoutes.answerEvent_iff_native _ _ _ _ _ z).mpr
      ⟨0,t,⟨ht0,hat.2.1⟩,he⟩
  · intro hact
    obtain ⟨k,t,_,he⟩ := (ConditionalRoutes.answerEvent_iff_native _ _ _ _ _ z).mp hact
    apply hb.2
    exact ⟨k,t,by rw [physicalGlobal_native_event] at he; exact he⟩

end
end MindFormal.A595Carried.Active
