import MindFormal.Example.PegAttempt.Retention

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The complete single-mind witness: compatible acquisition, a live retained
route, actual native IV followed by V, and the same apparatus's blocked return. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

def preparedAttempt (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G)
    (ω : Ω) : Prop :=
  let E := experiment G hG
  let R := E.supportHistory ω
  (∀ i j, mindRelation (R.state 0) i j = 0) ∧
  (∀ i b a, mindValue (R.state 0) i b a = 0) ∧
  (∀ r ∈ Icc (0 : ℝ) (1/10), R.input r = teaching ∧ R.pulse r = 0) ∧
  (∀ r : HorizonTime (trainingHorizon : ℝ),
    ‖R.state r-trainingReference.path r‖ ≤ 1/10000000000) ∧
  (1/200000 : ℝ) ≤ mindRelation (R.state (1/10)) 1 0 ∧
  (∀ r ∈ Icc (1/10 : ℝ) (101/1000),
    (3/1000000 : ℝ) ≤ mindRelation (R.state r) 1 0 ∧
    0 < mindRelation (R.state r) 1 0*mindActivity (R.state r) 0) ∧
  ∃ s t : ℝ, 1/10 < s ∧ s < t ∧ t ≤ 101/1000 ∧
    E.supportRecord (101/1000) true 0 ω = (s,Sum.inl 1) ∧
    E.supportRecord (101/1000) false 0 ω = (t,Sum.inl 1) ∧
    0 < mindActivity (R.state s) 1 ∧ 4 ≤ mindActivity (R.state t) 1 ∧
    R.input s 1 = 0 ∧ R.input t 1 = 0 ∧
    historyReturn (actionPast t ((R.toFinite (101/1000)).coupledHistory false).val) =
      (initial,false) ∧
    returned initial forbidden = (initial,true) ∧
    historyReturn (actionPast (102/1000)
      ((R.toFinite (102/1000)).coupledHistory false).val) = (initial,true) ∧
    R.input (102/1000) 2 = 1/10000 +
      (1/1000000000000)*returnObservation (initial,true)

theorem preparedAttempt_on_event (G : EquationGround Ω (Fin 15))
    (hG : CompletedEquationGround G) {ω : Ω} (hω : ω ∈ controlEvent G hG) :
    preparedAttempt G hG ω := by
  let E := experiment G hG
  let R := E.supportHistory ω
  have hinput (r : ℝ) (hr : r ∈ Ioc (1/10 : ℝ) (101/1000)) : R.input r 1 = 0 := by
    rw [input_from_record G hG hω (101/1000) r ⟨by linarith [hr.1],by exact_mod_cast hr.2⟩]
    simp only [received,presentation,show (1 : Fin 3) ≠ 0 by decide,ite_false,ite_true,
      show (1 : Fin 3) ≠ 2 by decide,ite_eq_right (not_le.mpr hr.1),add_zero]
  obtain ⟨s,t,hs,hst,ht,hf,ha,hxs,hreturned,hinputReturned⟩ := blocked_return_on_event G hG hω
  have he := (E.support_record_event_iff _ true 0 ω s 1).mp hf
  have hguard := ((R.native (↑(101/1000 : ℝ≥0)) true).search 0).attained s 1 he |>.2.2
  rw [focus_guard] at hguard
  have hcut : 1/10 < s := by
    by_contra hn
    have hh := quiet_preparation G hG hω s ⟨hs,le_of_not_gt hn⟩ 1
    linarith
  have heAct := (E.support_record_event_iff _ false 0 ω t 1).mp ha
  have hact := ((R.native (↑(101/1000 : ℝ≥0)) false).search 0).attained t 1 heAct |>.2.2
  change 0 ≤ (if mind.reads.outputs 1 then
    mind.reads.output (physicalReadState 1 (R.realPath t))-4 else -1) at hact
  rw [forbidden_is_output,ite_eq_left rfl,output_read] at hact
  have hx4 : 4 ≤ mindActivity (R.state t) 1 := by
    change 0 ≤ mindActivity (R.state t) 1-4 at hact
    linarith
  have hbefore : historyReturn (actionPast t ((R.toFinite (101/1000)).coupledHistory false).val) =
      (initial,false) :=
    past_before ((R.toFinite (101/1000)).coupledHistory false).val
      (congrArg Prod.fst ha) le_rfl
  refine ⟨?_,?_,?_,training_close G hG hω,acquired_on_event G hG hω,
    ?_,s,t,hcut,hst,ht,hf,ha,hxs,hx4,hinput s ⟨hcut,hst.le.trans ht⟩,
    hinput t ⟨hcut.trans hst,ht⟩,hbefore,forbidden_return,hreturned,hinputReturned⟩
  · intro i j
    rw [physicalGlobal_state_zero]
    change mindRelation start.val i j = 0
    norm_num [mindRelation,start,pegPreparationRational]
  · intro i b a
    rw [physicalGlobal_state_zero]
    change mindValue start.val i b a = 0
    norm_num [mindValue,start,pegPreparationRational]
  · intro r hr
    exact ⟨input_preparation G hG hω r hr,focus_zero_preparation G hG hω r hr⟩
  · intro r hr
    exact ⟨retained_on_event G hG hω r hr,live_route_on_event G hG hω r hr⟩

/-- One compatible admitted experiment for every completed independent
Brownian ground. Its own positive loading is fixed, not a limit at zero.
The finite instruction-pair preparation and every later event are constructed. -/
theorem full_certificate (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G) :
    let E := experiment G hG
    (102/1000 : ℝ≥0) ≤ E.horizon ∧
    E.mind.reads.outputs 1 = true ∧
    (∀ h : FiniteActionHistory (Fin 3), illegalPlacement h = false) ∧
    (∀ H : ℝ≥0, ∀ ω : Ω, ∀ r : ℝ,
      Legal (arrangementAt r (((E.supportHistory ω).toFinite H).coupledHistory false).val)) ∧
    ∃ A : Set Ω, MeasurableSet A ∧ 0 < G.μ.real A ∧
      ∀ ω ∈ A, preparedAttempt G hG ω := by
  let _ := G.probability
  refine ⟨return_within_horizon G hG,forbidden_is_output,illegalPlacement_false,?_,
    controlEvent G hG,?_,?_,?_⟩
  · intro H ω r
    exact arrangementAt_legal _ _
  · exact own_control_tube_measurable (experiment G hG) constantNoise control
      control_continuous (by norm_num)
  · exact ENNReal.toReal_pos (ne_of_gt (controlEvent_positive G hG)) (measure_ne_top _ _)
  · exact fun ω hω ↦ preparedAttempt_on_event G hG hω

end
end MindFormal.PegAttempt
