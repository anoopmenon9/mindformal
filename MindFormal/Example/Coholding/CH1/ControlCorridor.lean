import MindFormal.Example.Coholding.CH1.ControlForcing
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Complete own-run continuity at the second control. The original
native IV/V events and returned input, including the step at zero, are
derived from the original histories and charged in the comparison. -/
namespace MindFormal.CoholdingCH1.Controls
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem allowances_norm : ‖allowances‖ = noiseAllowance := by
  apply le_antisymm allowances_norm_bound
  have hh := norm_le_pi_norm allowances (.inl (0,0))
  simpa only [allowances,Real.norm_of_nonneg allowance_positive.le] using hh

theorem native_residual (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (finiteHorizon:ℝ)) (z : State) (hz : PhysicalMindState z)
    (hclose : ‖z-path joint t‖ ≤ 1/5) :
    ‖assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
      (((run joint e he G hG).supportHistory ω).input t)
      (((run joint e he G hG).supportHistory ω).pulse t) z-forcing joint t‖ ≤
        (10:ℝ)^25*‖z-path joint t‖+2*(10:ℝ)^25*(epsilon:ℝ)^2 := by
  rw [(native_short_window joint epsilon epsilon_positive epsilon_admissible e he G hG ω).2.2 t t.property,
    held_mode_value,←forcing_eq joint e t]
  have hi := actual_input_bounds joint e he G hG ω hω t
  have hz1 : ‖z‖ ≤ 1 := by
    have hh := norm_le_norm_sub_add z (path joint t)
    linarith [norm_bound joint t]
  have hl := local_drift_lipschitz joint e _ _ holdingFocus hi.1 (right_input_bounds joint)
    holding_focus_bounds z (path joint t) hz (physical joint t) hz1 ((norm_bound joint t).trans (by norm_num))
  apply hl.trans
  nlinarith [mul_le_mul_of_nonneg_left hi.2 (by positivity : (0:ℝ) ≤ (10:ℝ)^25)]

theorem corridor (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (hdriver : ∀ (t : ℝ≥0) (ht : t ≤ finiteHorizon),
      ‖((run joint e he G hG).supportHistory ω).driver t-
        innovation joint ⟨t,t.coe_nonneg,by exact_mod_cast ht⟩‖ ≤ noiseAllowance) :
    ∀ t : HorizonTime (finiteHorizon:ℝ),
      ‖((run joint e he G hG).supportHistory ω).state t-path joint t‖ ≤ errorCap := by
  let X := (run joint e he G hG).supportHistory ω
  let D := X.toFinite finiteHorizon
  have hstate (t : HorizonTime (finiteHorizon:ℝ)) : D.response D.coupledHistory t = X.state t := by
    have hh := physicalGlobal_state_eq X finiteHorizon t t.property
    exact ((Set.IccExtend_val finiteHorizon.coe_nonneg _ t).symm.trans hh.symm)
  let f := fun z ↦ assembledDrift X.data (D.coupledInput z) (D.coupledMode z)
    ((D.response D.coupledHistory).IccExtend finiteHorizon.coe_nonneg z)
  obtain ⟨_,_,hf,hxeq⟩ := physical_response_spec D D.coupledHistory
  have hinputs (t : HorizonTime (finiteHorizon:ℝ)) : D.coupledInput t = X.input t :=
    (physicalGlobal_input_eq X finiteHorizon t t.property).symm
  have hmodes (t : HorizonTime (finiteHorizon:ℝ)) : D.coupledMode t = X.pulse t :=
    (funext (physicalGlobal_pulse_eq X finiteHorizon t t.property)).symm
  have hlocal (t : HorizonTime (finiteHorizon:ℝ))
      (ht : ‖D.response D.coupledHistory t-path joint t‖ ≤ 1/5) :
      ‖f t-forcing joint t‖ ≤
        (10:ℝ)^25*‖D.response D.coupledHistory t-path joint t‖+2*(10:ℝ)^25*(epsilon:ℝ)^2 := by
    dsimp only [f]
    rw [show (D.response D.coupledHistory).IccExtend finiteHorizon.coe_nonneg t =
      D.response D.coupledHistory t from Set.IccExtend_val finiteHorizon.coe_nonneg _ t,
      hinputs,hmodes,hstate]
    rw [hstate] at ht
    exact native_residual joint e he G hG ω hω t _ (X.realPath t).property ht
  have hz : ‖D.response D.coupledHistory ⟨0,le_rfl,finiteHorizon.coe_nonneg⟩-
      path joint ⟨0,le_rfl,finiteHorizon.coe_nonneg⟩‖ < 1/5 := by
    rw [hstate,physicalGlobal_state_zero X]
    change ‖(start joint epsilon).val-state joint 0‖ < 1/5
    rw [initial,sub_self,norm_zero]
    norm_num
  have hclear : 2*(0+noiseAllowance+mismatchBudget)*Real.exp (2*(10:ℝ)^25*finiteHorizon) < 1/5 := by
    rw [←allowances_norm]
    exact transfer_error_bound.2.2
  have hh := reflectedForcing_corridor_closed finiteHorizon.coe_nonneg mindFloor f (forcing joint)
    hf ((forcing_continuous joint).intervalIntegrable _ _) D.start.val (start joint epsilon).val
    D.driver (innovation joint) (D.response D.coupledHistory) (path joint) hxeq (controlled_equation joint)
    (d0 := 0) (dw := noiseAllowance) (L := (10:ℝ)^25) (Δ := mismatchBudget)
    le_rfl allowance_positive.le (by positivity) (by unfold mismatchBudget; positivity)
    (by change ‖(start joint epsilon).val-(start joint epsilon).val‖ ≤ 0; simp)
    (fun _ _ t _ ↦ hdriver ⟨t,t.property.1⟩ (by exact_mod_cast t.property.2))
    (fun _ ↦ 2*(10:ℝ)^25*(epsilon:ℝ)^2) intervalIntegrable_const (by
      intro t
      rw [intervalIntegral.integral_const]
      change ((t:ℝ)-0)*(2*(10:ℝ)^25*(epsilon:ℝ)^2) ≤ mismatchBudget
      unfold mismatchBudget
      nlinarith [mul_le_mul_of_nonneg_right t.property.2
        (show 0 ≤ 2*(10:ℝ)^25*(epsilon:ℝ)^2 by positivity)]) hlocal hz hclear
  intro t
  have ht := (hh t).1
  rw [hstate] at ht
  apply ht.trans
  rw [←allowances_norm]
  exact transfer_error_bound.1

end
end MindFormal.CoholdingCH1.Controls
