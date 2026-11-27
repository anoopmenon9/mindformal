import MindFormal.Example.Overlap.TestTargets
import MindFormal.Run.FiniteReference.ActivityWindow
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Actual activity transfer after the constructed teaching. The comparison
contains only a declared matrix and the activity ODE, while all actual writers
continue. Construction and finite-time margins of the source references are
separate ordinary obligations. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
open scoped NNReal

structure ActivityReference (B : Bank) (u : ℝ → Fin 18 → ℝ) where
  path : C(HorizonTime H, Fin 18 → ℝ)
  integrable : IntervalIntegrable
    (fun t ↦ heldTarget B (u t) (path.IccExtend (by norm_num [H]) t)-
      path.IccExtend (by norm_num [H]) t) volume 0 H
  equation : reflectedForcing (by norm_num [H]) (fun _ ↦ true)
    (fun t ↦ heldTarget B (u t) (path.IccExtend (by norm_num [H]) t)-
      path.IccExtend (by norm_num [H]) t) integrable 0 0 = path

/-- Source (23)--(24), with the actual entering activity and original
driver increments. P: an actual full run with the printed coefficients.
E: its already proved teaching and test-input identity/bounds, original
driver event, and a verified comparison ODE. U for the case: construct that
ODE and prove its read margins; no holding probability is a premise. -/
theorem test_activity_control (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (B : Bank) (htaught : Taught B X)
    {T : ℝ} (hξ : DriverBound X T) (hT : trainEnd B+H ≤ T)
    (u : ℝ → Fin 18 → ℝ) (R : ActivityReference B u)
    (hin : ∀ t ∈ Ioo (trainEnd B) (trainEnd B+H), ∀ i, X.input t i ∈ Icc (0 : ℝ) 1)
    (hinput : ∀ t : HorizonTime H, X.input (trainEnd B+t) = u t) :
    ∀ t : HorizonTime H,
      ‖mindActivity (X.state (trainEnd B+t))-R.path t‖ ≤ activityError ∧
      ‖mindActivity (X.state (trainEnd B+t))-R.path t‖ < epsX := by
  have hH : 0 ≤ H := by norm_num [H]
  have ha := (training_duration_bounds B).1.le
  let total : ℝ≥0 := ⟨trainEnd B+H,by linarith⟩
  let c : HorizonTime (total : ℝ) := ⟨trainEnd B,ha,by change trainEnd B ≤ trainEnd B+H; linarith⟩
  have hlen : (total : ℝ)-(c : ℝ) = H := by change (trainEnd B+H)-trainEnd B = H; ring
  obtain ⟨f,hf,w,x,he,hread⟩ := X.activity_window_equation_length total c H hH hlen
  have hx (t : HorizonTime H) : x t = mindActivity (X.state (trainEnd B+t)) := (hread t).1
  have hν : X.data.activity.ν = 1 := by
    rw [hd]
    norm_num [mind,base,RationalMind.toInstance,EquationInstance.drift,CoholdingExample.rationalData]
  have hw (t : HorizonTime H) : ‖w t‖ ≤ 2*bN := by
    apply (pi_norm_le_iff_of_nonneg (by have := bN_pos; positivity)).mpr
    intro i
    rw [Real.norm_eq_abs,(hread t).2.1]
    exact driver_increment hξ ha (by linarith [t.property.1])
      (by linarith [hH,hT]) (by linarith [t.property.2,hT]) _
  have hstart : ‖mindActivity (X.state (trainEnd B))-(0 : Fin 18 → ℝ)‖ ≤ gamma := by
    rw [sub_zero]
    apply (pi_norm_le_iff_of_nonneg gamma_pos.le).mpr
    intro i
    have hn : 0 ≤ mindActivity (X.state (trainEnd B)) i := (X.realPath _).property.1 i
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact (htaught.cleared i).1.le
  have hrows := test_rows_control X hd B htaught hξ hT hin
  let g := fun t ↦ heldTarget B (u t) (R.path.IccExtend hH t)-R.path.IccExtend hH t
  have hfg (t : HorizonTime H) :
      ‖f t-g t‖ ≤ (1+n^2*K)*‖x t-R.path t‖+n*(3*a+n*gamma) := by
    have hunit := activity_trace_unit_box X hd htaught.blank_start hξ (t := trainEnd B+t)
      ⟨by linarith [t.property.1],by linarith [t.property.2,hT]⟩
    have htarget := target_test_error B (u := X.input (trainEnd B+t))
      (q := X.pulse (trainEnd B+t)) (z := X.state (trainEnd B+t)) (y := R.path t)
      (X.realPath (trainEnd B+t)).property hunit.1 hunit.2 (pulse_interval X _)
      (fun l ↦ (hrows _ ⟨by linarith [t.property.1],by linarith [t.property.2]⟩ l).le)
    have hg : g t = heldTarget B (u t) (R.path t)-R.path t := by
      dsimp [g]
      rw [Set.IccExtend_val]
    apply (pi_norm_le_iff_of_nonneg (by
      have := gamma_pos; have := a_pos; dsimp [n,K]; positivity)).mpr
    intro i
    have hi := htarget i
    rw [hinput t,← hx t] at hi
    have hxi : |x t i-R.path t i| ≤ ‖x t-R.path t‖ := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (x t-R.path t) i
    rw [Real.norm_eq_abs,Pi.sub_apply,hg,Pi.sub_apply,(hread t).2.2,hν,one_mul]
    rw [actual_target X hd,hinput t]
    have heq : fullTarget (u t) (X.pulse (trainEnd B+t)) (X.state (trainEnd B+t)) i-x t i-
        (heldTarget B (u t) (R.path t) i-R.path t i) =
        (fullTarget (u t) (X.pulse (trainEnd B+t)) (X.state (trainEnd B+t)) i-
          heldTarget B (u t) (R.path t) i)-(x t i-R.path t i) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith)
  have hbudget (t : HorizonTime H) :
      (∫ s in (0 : ℝ)..(t : ℝ), n*(3*a+n*gamma)) ≤ H*n*(3*a+n*gamma) := by
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have hp : 0 ≤ n*(3*a+n*gamma) := by have := a_pos; have := gamma_pos; dsimp [n]; positivity
    nlinarith [mul_le_mul_of_nonneg_right t.property.2 hp]
  have hh := reflectedForcing_corridor_prefix hH (fun _ ↦ true) f g hf R.integrable
    (mindActivity (X.state (trainEnd B))) 0 w 0 x R.path he R.equation
    gamma_pos.le (by have := bN_pos; positivity : 0 ≤ 2*bN)
    (by norm_num [n,K] : 0 ≤ 1+n^2*K)
    (by have := a_pos; have := gamma_pos; dsimp [H,n]; positivity : 0 ≤ H*n*(3*a+n*gamma))
    hstart ⟨H,hH,le_rfl⟩ (fun t _ ↦ by simpa only [ContinuousMap.zero_apply,sub_zero] using hw t)
    (fun _ ↦ n*(3*a+n*gamma)) intervalIntegrable_const hbudget (fun t _ ↦ hfg t)
  intro t
  have he' := hh t t.property.2
  have ht : 2*(gamma+2*bN+H*n*(3*a+n*gamma))*Real.exp (2*(1+n^2*K)*(t : ℝ)) ≤
      activityError := by
    unfold activityError C
    rw [show 2*(gamma+2*bN+H*n*(3*a+n*gamma)) =
      2*gamma+4*bN+2*H*n*(3*a+n*gamma) by ring]
    apply mul_le_mul_of_nonneg_left _ (by
      have := gamma_pos; have := bN_pos; have := a_pos; dsimp [H,n]; positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left t.property.2 (by norm_num [n,K])
  rw [hx] at he'
  exact ⟨he'.trans ht,(he'.trans ht).trans_lt activity_error_small.2⟩

end
end MindFormal.OverlapSource
