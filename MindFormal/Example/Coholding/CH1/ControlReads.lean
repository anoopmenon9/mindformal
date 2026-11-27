import MindFormal.Example.Coholding.CH1.ControlPath
import MindFormal.Example.Coholding.CH1.IndependentGround
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Full-pool margins in the two constructed control corridors. -/
namespace MindFormal.CoholdingCH1.Controls
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem initial_distance (joint : Bool) (t : HorizonTime (finiteHorizon:ℝ)) :
    ‖path joint t-(reference joint).path ⟨0,le_rfl,finiteHorizon.coe_nonneg⟩‖ ≤
      100*(epsilon:ℝ)^2 := by
  rw [ResidualReference.initial]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 100*(epsilon:ℝ)^2)).mpr
  intro c
  rw [Real.norm_eq_abs]
  change |state joint (t:ℝ) c-(start joint epsilon).val c| ≤ _
  rcases c with ij | (i | (⟨i,b,a⟩ | il))
  · simp only [state,sub_self,abs_zero]; positivity
  · simp only [state,sub_self,abs_zero]; positivity
  · simp only [state]
    have hz : (start joint epsilon).val (.inr (.inr (.inl (i,b,a)))) = 0 := by
      simp [start,initialQ]
    rw [hz,sub_zero]
    split_ifs
    · rw [abs_of_nonneg (learned_bounds joint b t).1]
      exact (learned_bounds joint b t).2
    · simp only [abs_zero]; positivity
  · simp only [state,sub_self,abs_zero]; positivity

theorem read_bound_of_distance (k : Read) (t : HorizonTime (finiteHorizon:ℝ))
    (zj zs : State) (hzj : PhysicalMindState zj) (hzs : PhysicalMindState zs)
    (hnj : ‖zj‖ ≤ 1) (hns : ‖zs‖ ≤ 1) (hheld : 1/20 ≤ mindActivity zj 1)
    {b : ℝ} (hbj : ‖zj-(reference true).path t‖ ≤ b)
    (hbs : ‖zs-(reference false).path t‖ ≤ b) :
    |stateRead k epsilon zj zs-
      (epsilon:ℝ)*((leading0 k:ℝ)+(leading1 k:ℝ)*((t:ℝ)/(epsilon:ℝ)))| ≤
        (10:ℝ)^25*b+(10:ℝ)^25*(epsilon:ℝ)^2 := by
  have hh := window_box t
  have hy := (CoholdingSource.held_activity_bounds true hh.1 hh.2 1 (Or.inl rfl)).1
  rw [←approximate_activity] at hy
  have hl := paired_read_lipschitz k _ _ _ _
    (pair_in_box _ _ hzj hzs hnj hns hheld)
    (pair_in_box _ _ (reference_physical true hh.1 hh.2) (reference_physical false hh.1 hh.2)
      ((reference_norm_bound true t).trans (by norm_num))
      ((reference_norm_bound false t).trans (by norm_num)) (by linarith)) hbj hbs
  have hr := read_bound k hh.1 (scaled_time t)
  rw [eval_readE,mul_div_cancel₀ _ (show (epsilon:ℝ) ≠ 0 by norm_num [epsilon])] at hr
  exact (abs_sub_le _ _ _).trans (add_le_add hl hr)

variable {Ω : Type*} [MeasurableSpace Ω]

def gap (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) : ℝ :=
  nativeTarget true e he (arm G true) (completed G hG true) ω t-
    nativeTarget false e he (arm G false) (completed G hG false) ω t

theorem gap_zero (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : ∀ joint, (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω) :
    gap e he G hG ω 0 < 0 := by
  unfold gap
  rw [initial_target_eq true e he (arm G true) (completed G hG true) ω (hω true),
    initial_target_eq false e he (arm G false) (completed G hG false) ω (hω false)]
  have h : (initialTargetQ true:ℝ) < (initialTargetQ false:ℝ) :=
    Rat.cast_lt.mpr initial_cost_check.2
  linarith

theorem gap_right (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : ∀ joint, (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (finiteHorizon:ℝ)) (ht : 0 < (t:ℝ)) :
    gap e he G hG ω t = stateRead 2 epsilon
      (((pairedRun e he G hG true).supportHistory ω).state t)
      (((pairedRun e he G hG false).supportHistory ω).state t) := by
  unfold gap
  rw [native_target_eq true e he (arm G true) (completed G hG true) ω (hω true) t ht,
    native_target_eq false e he (arm G false) (completed G hG false) ω (hω false) t ht]
  rfl

theorem crossing (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : ∀ joint, (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω)
    (hc : ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
      ‖((pairedRun e he G hG joint).supportHistory ω).state t-(reference joint).path t‖ ≤ errorCap) :
    0 < gap e he G hG ω crossTime := by
  rw [gap_right e he G hG ω hω crossTime (by norm_num [crossTime,epsilon])]
  have hp (joint) := (((pairedRun e he G hG joint).supportHistory ω).realPath crossTime).property
  have hn (joint) := tube_state_norm joint e he (arm G joint) (completed G hG joint) ω (hc joint) crossTime
  have hh := actual_held true e he (arm G true) (completed G hG true) ω (hc true) crossTime 1 (Or.inl rfl)
  have hr := read_bound_of_distance 2 crossTime _ _ (hp true) (hp false) (hn true) (hn false)
    hh.le (hc true crossTime) (hc false crossTime)
  have ht : (crossTime:ℝ)/(epsilon:ℝ) = 15 := by norm_num [crossTime,epsilon]
  rw [ht] at hr
  norm_num [leading0,leading1] at hr
  change 0 < stateRead 2 epsilon
    (((pairedRun e he G hG true).supportHistory ω).realPath crossTime).val
    (((pairedRun e he G hG false).supportHistory ω).realPath crossTime).val
  have hm : (10:ℝ)^25*errorCap+(10:ℝ)^25*(epsilon:ℝ)^2 <
      (epsilon:ℝ)*(-1/101+(199/202000)*15) := by norm_num [epsilon,errorCap]
  linarith [(abs_le.mp hr).1]

theorem noncrossing (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : ∀ joint, (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω)
    (hc : ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
      ‖((pairedRun e he G hG joint).supportHistory ω).state t-path joint t‖ ≤ errorCap) :
    ∀ t : HorizonTime (finiteHorizon:ℝ), gap e he G hG ω t < 0 := by
  intro t
  by_cases ht : 0 < (t:ℝ)
  · rw [gap_right e he G hG ω hω t ht]
    have hp (joint) := (((pairedRun e he G hG joint).supportHistory ω).realPath t).property
    have hn (joint) : ‖((pairedRun e he G hG joint).supportHistory ω).state t‖ ≤ 1 := by
      have hh := norm_le_norm_sub_add (((pairedRun e he G hG joint).supportHistory ω).state t)
        (path joint t)
      have hec : errorCap < 1/5 := by norm_num [errorCap,epsilon]
      linarith [hc joint t,norm_bound joint t]
    have hh : 1/20 ≤ mindActivity (((pairedRun e he G hG true).supportHistory ω).state t) 1 := by
      have hd := (norm_le_pi_norm
        (((pairedRun e he G hG true).supportHistory ω).state t-path true t) (.inr (.inl 1))).trans (hc true t)
      change |mindActivity (((pairedRun e he G hG true).supportHistory ω).state t) 1-
        mindActivity (state true (t:ℝ)) 1| ≤ errorCap at hd
      rw [activities] at hd
      norm_num at hd
      have hec : errorCap < 1/100 := by norm_num [errorCap,epsilon]
      linarith [(abs_le.mp hd).1]
    have hi (joint) : ‖((pairedRun e he G hG joint).supportHistory ω).state t-
        (reference joint).path ⟨0,le_rfl,finiteHorizon.coe_nonneg⟩‖ ≤
          errorCap+100*(epsilon:ℝ)^2 :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (hc joint t) (initial_distance joint t))
    have hr := read_bound_of_distance 2 ⟨0,le_rfl,finiteHorizon.coe_nonneg⟩ _ _
      (hp true) (hp false) (hn true) (hn false) hh (hi true) (hi false)
    norm_num [leading0,leading1] at hr
    change stateRead 2 epsilon
      (((pairedRun e he G hG true).supportHistory ω).realPath t).val
      (((pairedRun e he G hG false).supportHistory ω).realPath t).val < 0
    have hm : (10:ℝ)^25*(errorCap+100*(epsilon:ℝ)^2)+(10:ℝ)^25*(epsilon:ℝ)^2 <
      (epsilon:ℝ)/101 := by norm_num [errorCap,epsilon]
    linarith [(abs_le.mp hr).2]
  · have hz : (t:ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property.1
    rw [hz]
    exact gap_zero e he G hG ω hω

end
end MindFormal.CoholdingCH1.Controls
