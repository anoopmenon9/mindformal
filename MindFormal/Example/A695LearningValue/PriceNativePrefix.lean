import MindFormal.Example.A695LearningValue.PriceCommonPreparation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_good_view (information priced : Bool) (v w : Fin 2) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (nativeExperiment information priced v hs hn G hG).data.toPhysicalNoiseData.Good ω) :
    (nativeExperiment information priced w hs hn G hG).data.toPhysicalNoiseData.Good ω := by
  refine ⟨hg.1,hg.2.1,?_⟩
  intro h hh H hH
  refine ⟨20,by norm_num,?_⟩
  intro t ht
  exact nativeInput_norm information priced w t

theorem native_driver_view (information priced : Bool) (v w : Fin 2) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (nativeExperiment information priced v hs hn G hG).data.toPhysicalNoiseData.Good ω) :
    (nativeGlobal information priced v hs hn G hG ω).driver=
      (nativeGlobal information priced w hs hn G hG ω).driver := by
  have hw := native_good_view information priced v w hs hn G hG ω hg
  ext t c
  dsimp only [nativeGlobal,PhysicalNoiseData.globalData]
  rw [dite_eq_left hg,dite_eq_left hw]
  rfl

/-- The two diagnostic views have exactly the same actual complete training
state and history. The views first differ after time eight. -/
theorem native_training_same (information priced : Bool) (view : Fin 2) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (nativeExperiment information priced 0 hs hn G hG).data.toPhysicalNoiseData.Good ω) :
    ∀ t ∈ Icc 0 (8 : ℝ),
      (nativeGlobal information priced view hs hn G hG ω).state t=
        (nativeGlobal information priced 0 hs hn G hG ω).state t := by
  let Z := nativeGlobal information priced 0 hs hn G hG ω
  let w := nativeWindowDriver Z 0 8
  let d := slowDrift information (s:ℝ)
  have hsol (j : Fin 2) : PhysicalFixedSolution (by norm_num : (0 : ℝ)≤8) d
      (input true priced 0) (fun _ ↦ heldMode none) 0 w
      (nativeWindowPath (nativeGlobal information priced j hs hn G hG ω) 0 8) := by
    let P := nativeGlobal information priced j hs hn G hG ω
    have hj := native_good_view information priced 0 j hs hn G hG ω hg
    have hx := native_window_solution P (by norm_num : (0 : ℝ)≤0) (by norm_num : (0 : ℝ)≤8)
    have hd : P.data=d := native_global_drift information priced j hs hn G hG ω
    rw [hd] at hx
    have hi : EqOn (fun t ↦ P.input (0+t)) (input true priced 0) (Icc 0 (8 : ℝ)) := by
      intro t ht
      dsimp only
      rw [zero_add,native_actual_input information priced j hs hn G hG ω hj ht.1]
      exact ite_eq_left ht.2
    have hq : EqOn (fun t ↦ P.pulse (0+t)) (fun _ ↦ heldMode none) (Icc 0 (8 : ℝ)) := by
      intro t ht
      exact native_global_pulse information priced j hs hn G hG ω (by linarith [ht.1])
    have he := AstraCarried.fixed_solution_congr_on hx hi hq
    have hz : P.state 0=0 := physicalGlobal_state_zero P
    have hw : nativeWindowDriver P 0 8=w := by
      have hh := native_driver_view information priced j 0 hs hn G hG ω hj
      ext t c
      change (P.driver _-P.driver _) c=(Z.driver _-Z.driver _) c
      rw [hh]
    rwa [hz,hw] at he
  obtain ⟨x,hx,hu⟩ := physicalDrift_nonexplosion d (slow_regular_real information s)
    (fun l ↦ by change 0 ≤ (drift information).rate l; rw [native_rate]; norm_num)
    (by norm_num : (0 : ℝ)≤8) (by norm_num : (0 : ℝ)≤1)
    (input true priced 0) (fun _ ↦ heldMode none) (input_measurable true priced 0)
    measurable_const (fun t _ ↦ input_norm true priced 0 t)
    (fun t _ i ↦ (input_bounds true priced 0 t i).1) (by intros; simp [heldMode])
    0 (by constructor <;> intros <;> exact le_rfl) w
    (by change Z.driver _-Z.driver _=0; simp)
    (by
      intro t i l
      change mindTrace (Z.driver _) i l-mindTrace (Z.driver _) i l=0
      rw [Z.driver_trace,Z.driver_trace,sub_self])
  have he := (hu _ (hsol view)).trans (hu _ (hsol 0)).symm
  intro t ht
  simpa only [nativeWindowPath,ContinuousMap.coe_mk,zero_add] using
    congrArg (fun p ↦ p ⟨t,ht⟩) he

end
end MindFormal.A695LearningValue.Price
