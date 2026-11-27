import MindFormal.Example.A695LearningValue.PriceParameters
import MindFormal.Run.A695LearningValue.ActivityLabelRead
import MindFormal.Run.A695LearningValue.UniformShortBox

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def threeLabel (information priced : Bool) (view : Fin 2) (P : ReadBudget information)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) : Fin 4 :=
  activityLabel (nativeGlobal information priced view P.s_positive hn G hG ω)
    (8+pulseLength) P.H_positive.le P.α concept

def hubEmbed (i : Fin 2) : Fin 4 := ⟨i.val+2,by omega⟩

/-- Grouping reads all three concepts; informative price reads only the
hub, with distinct codes for hub arrival and no arrival. -/
def observedLabel (information priced : Bool) (view : Fin 2) (P : ReadBudget information)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) : Fin 4 :=
  if information then hubEmbed (activityLabel
    (nativeGlobal information priced view P.s_positive hn G hG ω)
    (8+pulseLength) P.H_positive.le P.α (fun _ : Fin 1 ↦ hub))
  else threeLabel information priced view P hn G hG ω

/-- The pulse and short read follow the original native full-state run.
Every writer and trace keeps moving, and neither an observed corridor
nor the desired label is a premise. -/
theorem native_three_read_success (information priced : Bool) (view : Fin 2)
    (P : ReadBudget information) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg :
      (nativeExperiment information priced view P.s_positive hn G hG).data.toPhysicalNoiseData.Good
        ω)
    (hstart : ‖(nativeGlobal information priced view P.s_positive hn G hG ω).state 8 -
      pulseState information priced view (fun _ ↦ P.v) (trainingTrace priced) 0‖ ≤ P.d)
    (hw : ∀ t ∈ Icc 8 (8 + pulseLength + P.H),
      ‖(nativeGlobal information priced view P.s_positive hn G hG ω).driver t.toNNReal -
        (nativeGlobal information priced view P.s_positive hn G hG ω).driver 8‖ ≤ P.b) :
    threeLabel information priced view P hn G hG ω=
      labelCode (winner information priced view) := by
  let Z := nativeGlobal information priced view P.s_positive hn G hG ω
  let E := pulseError information P.s P.d P.b
  let a := 8+pulseLength
  have hpd := P.d_positive
  have hpb := P.b_positive
  have hpv := P.v_positive
  have hs0 : (0:ℝ) < P.s := Rat.cast_pos.mpr P.s_positive
  have hpM := pulseM_nonnegative information
  have hpT := pulseLength_positive
  have hEp : 0 ≤ E := by
    dsimp [E,pulseError]
    positivity
  have ha : 0 ≤ a := by dsimp [a]; linarith [pulseLength_positive]
  have hpp := native_pulse_enclosure information priced view P.s_positive P.s_small hn G hG ω hg
    (fun _ ↦ P.v) (fun _ ↦ by rw [abs_of_pos P.v_positive]; exact P.v_small)
    P.d_positive.le P.b_positive.le hstart
    (fun t ht ↦ hw t ⟨ht.1,by linarith [ht.2,P.H_positive]⟩) P.pulse_small
  have hentry : ‖Z.state a-queryCenter information priced view‖ ≤ E+P.v := by
    exact (norm_sub_le_norm_sub_add_norm_sub (Z.state a)
      (pulseState information priced view (fun _ ↦ P.v) (trainingTrace priced) pulseLength)
      (queryCenter information priced view)).trans (add_le_add
        (hpp ⟨pulseLength,pulseLength_positive.le,le_rfl⟩)
        (pulse_endpoint_distance information priced view (fun _ ↦ P.v) P.v_positive.le
          (fun _ ↦ le_of_eq (abs_of_pos P.v_positive))))
  have hwread (t : ℝ) (ht : t ∈ Icc a (a+P.H)) :
      ‖Z.driver t.toNNReal -Z.driver a.toNNReal‖ ≤ 2*P.b := by
    have ht' : t ∈ Icc 8 (8 + pulseLength + P.H) :=
      ⟨by linarith [ht.1,pulseLength_positive],ht.2⟩
    have ha' : a ∈ Icc 8 (8 + pulseLength + P.H) :=
      ⟨by dsimp [a]; linarith [pulseLength_positive],by dsimp [a]; linarith [P.H_positive]⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Z.driver 8) _).trans (by
      rw [norm_sub_rev (Z.driver 8)]
      linarith [hw t ht',hw a ha'])
  have hbox := global_short_box_uniform Z ha P.H_positive.le
    ⟨queryCenter information priced view,queryCenter_physical information priced view⟩
    P.C_positive (add_nonneg hEp P.v_positive.le) (show 0 ≤ 2*P.b by positivity)
    (queryCenter_norm information priced view) hentry hwread (readM information)
    (readM_nonnegative information)
    (by
      intro t ht z hz hzr
      rw [native_global_drift information priced view P.s_positive hn G hG ω]
      apply (slow_norm_bound information (Rat.cast_pos.mpr P.s_positive).le P.s_small _ _ z).trans
      apply physicalDrift_box_bound (drift information) (regular information)
        (by norm_num : (0:ℝ)≤20) (by norm_num : (0:ℝ)≤2)
      · rw [native_actual_input information priced view P.s_positive hn G hG ω hg (ha.trans ht.1)]
        exact nativeInput_norm information priced view t
      · rw [native_global_pulse information priced view P.s_positive hn G hG ω (ha.trans ht.1)]
        change ‖(0:Fin 7 → ℝ)‖ ≤ 1
        norm_num
      · exact hz.trans (by linarith [P.C_small])
      · rw [native_actual_input information priced view P.s_positive hn G hG ω hg (ha.trans ht.1)]
        exact fun i ↦ (nativeInput_bounds information priced view t i).1
      · rw [native_global_pulse information priced view P.s_positive hn G hG ω (ha.trans ht.1)]
        intros
        simp [heldMode]
      · exact hzr)
    P.read_box
  apply activity_label_from_bounds Z ha P.H_positive.le
    (by rw [native_global_drift]; exact native_nu information)
    P.α (1/4000) E (2*P.b) (by positivity) (by norm_num) (by norm_num) concept
    (winner information priced view) (by dsimp only [E]; nlinarith [P.rivals])
    (by nlinarith [P.arrival])
  · intro i _
    have he := hpp ⟨pulseLength,pulseLength_positive.le,le_rfl⟩
    have hc := (norm_le_pi_norm (Z.state a-
      pulseState information priced view (fun _ ↦ P.v) (trainingTrace priced) pulseLength)
      (.inr (.inl (concept i)))).trans he
    have hzero : mindActivity
        (pulseState information priced view (fun _ ↦ P.v) (trainingTrace priced) pulseLength)
        (concept i)=0 := by
      cases information <;> fin_cases i <;> fin_cases view <;>
        norm_num [mindActivity,pulseState,concept,f,fine,hub]
    change |mindActivity (Z.state a) (concept i)-mindActivity
      (pulseState information priced view (fun _ ↦ P.v) (trainingTrace priced) pulseLength)
      (concept i)| ≤ E at hc
    rw [hzero,sub_zero] at hc
    exact le_trans (le_abs_self _) hc
  · intro t ht i
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (norm_le_pi_norm (Z.driver t.toNNReal -Z.driver a.toNNReal)
        (.inr (.inl (concept i)))).trans (hwread t ht)
  · intro t ht i
    have ht0 : 0 ≤ t := ha.trans ht.1.le
    have hin : Z.input t=queryInput information priced view := by
      rw [native_actual_input information priced view P.s_positive hn G hG ω hg ht0]
      unfold nativeInput
      rw [ite_eq_right (by dsimp [a] at ht; linarith [ht.1,pulseLength_positive]),
        ite_eq_right (not_le.mpr ht.1)]
    have htarg : Z.target (concept i) t=
        target information (queryInput information priced view) (Z.state t) (concept i) := by
      unfold PhysicalGlobalData.target
      rw [native_global_drift,hin,
        native_global_pulse information priced view P.s_positive hn G hG ω ht0]
      rfl
    have hm := P.margin priced view (Z.state t) (hbox t ⟨ht.1.le,ht.2⟩) i
    rw [htarg]
    split_ifs with hi
    · rw [ite_eq_left hi] at hm
      refine ⟨hm.le,?_⟩
      have hb := (assembledTarget_bounds (drift information)
        (queryInput information priced view) (heldMode none) (Z.state t) (concept i)).2
      exact hb.le.trans (by linarith [(drift information).activity.g_pos])
    · simpa only [ite_eq_right hi] using hm

theorem native_read_success (information priced : Bool) (view : Fin 2)
    (P : ReadBudget information) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg :
      (nativeExperiment information priced view P.s_positive hn G hG).data.toPhysicalNoiseData.Good
        ω)
    (hstart : ‖(nativeGlobal information priced view P.s_positive hn G hG ω).state 8 -
      pulseState information priced view (fun _ ↦ P.v) (trainingTrace priced) 0‖ ≤ P.d)
    (hw : ∀ t ∈ Icc 8 (8 + pulseLength + P.H),
      ‖(nativeGlobal information priced view P.s_positive hn G hG ω).driver t.toNNReal -
        (nativeGlobal information priced view P.s_positive hn G hG ω).driver 8‖ ≤ P.b) :
    observedLabel information priced view P hn G hG ω=
      labelCode (winner information priced view) := by
  have he := native_three_read_success information priced view P hn G hG ω hg hstart hw
  cases information
  · exact he
  · have hh := activity_label_singleton
      (nativeGlobal true priced view P.s_positive hn G hG ω) (8+pulseLength)
      P.H_positive.le P.α concept 2 (winner true priced view) (by
        intro k hk
        cases priced <;> fin_cases view <;> fin_cases k <;> simp [winner] at hk ⊢) he
    change hubEmbed (activityLabel
      (nativeGlobal true priced view P.s_positive hn G hG ω) (8+pulseLength)
      P.H_positive.le P.α (fun _ : Fin 1 ↦ hub))=labelCode (winner true priced view)
    change hubEmbed (activityLabel
      (nativeGlobal true priced view P.s_positive hn G hG ω) (8+pulseLength)
      P.H_positive.le P.α (fun _ : Fin 1 ↦ concept 2))=_
    rw [hh]
    cases priced <;> fin_cases view <;> rfl

end
end MindFormal.A695LearningValue.Price
