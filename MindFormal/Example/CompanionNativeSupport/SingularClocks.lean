import MindFormal.Example.CompanionNativeSupport.SingularPath
import MindFormal.Run.NativeWindow
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.SingularBoundary
noncomputable section
open Set MeasureTheory PageReductions
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def hitTime : ℝ := -Real.log ((1+5*Real.exp (-1))/6)

theorem hitTime_bounds : 0 < hitTime ∧ hitTime < 1 := by
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp : 0 < (1+5*Real.exp (-1))/6 := by positivity
  have hl : Real.log ((1+5*Real.exp (-1))/6) < 0 :=
    Real.log_neg hp (by linarith)
  have hr : -1 < Real.log ((1+5*Real.exp (-1))/6) := by
    have hh := Real.log_lt_log he
      (show Real.exp (-1) < (1+5*Real.exp (-1))/6 by linarith)
    simpa only [Real.log_exp] using hh
  constructor <;> dsimp [hitTime] <;> linarith

theorem at_hit : 3*(1-Real.exp (-hitTime)) = parameters.action := by
  have hp : 0 < (1+5*Real.exp (-1))/6 := by positivity
  rw [show -hitTime = Real.log ((1+5*Real.exp (-1))/6) by simp [hitTime],
    Real.exp_log hp]
  dsimp [parameters]
  ring

theorem before_hit {t : ℝ} (ht : t < hitTime) :
    3*(1-Real.exp (-t)) < parameters.action := by
  have h := Real.exp_lt_exp.mpr (neg_lt_neg ht)
  rw [← at_hit]
  linarith

theorem proper_below {m t : ℝ} (hm2 : m ≤ 2) (ht : t ∈ Icc 0 1) :
    m*(1-Real.exp (-t)) < parameters.action := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
  have ht1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have hm' := mul_le_mul_of_nonneg_right hm2 (sub_nonneg.mpr ht1)
  dsimp [parameters]
  nlinarith

theorem endpoint_margin :
    316/1000 < (1-Real.exp (-1))/2 ∧
      3*(1-Real.exp (-1))-parameters.action = (1-Real.exp (-1))/2 := by
  have he : Real.exp (-1) < (368/1000:ℝ) := by
    rw [Real.exp_neg,inv_eq_one_div,div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  constructor
  · linarith
  · dsimp [parameters]; ring

theorem native_action_guard (R : PhysicalGlobalData 1 2 Unit Unit)
    (hr : R.reads = mind.reads) (t : ℝ) (i : Fin 1) :
    R.reads.guards false (R.realPath t) i = contrast (R.state t)-parameters.action := by
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rw [hr]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- All proper sum worlds are natively silent throughout the inclusive
unit horizon. No first-event absence is supplied. -/
theorem proper_silence (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (m : ℝ) (hm : 0 ≤ m) (hm2 : m ≤ 2) : ∀ᵐ ω ∂G.μ,∀ k,
    ((((experiment G hG m hm).supportHistory ω).native 1 false).search k).event = none := by
  filter_upwards [native_contrast G hG m hm] with ω hc k
  let R := (experiment G hG m hm).supportHistory ω
  let S := R.native 1 false
  have h0 : (S.search 0).event = none := by
    apply (native_none_iff (S.search 0)).mpr
    intro t ht i
    rw [S.initial_release] at ht
    rw [native_action_guard R rfl,hc t ht]
    exact sub_neg.mpr (proper_below hm2 ht)
  induction k with
  | zero => exact h0
  | succ k ih => exact S.terminal k ih

/-- Only the all-three input acts, at the source's exact first native
time. This is the constructed actual V clock, including its moving focus. -/
theorem full_first_action (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
    ((((experiment G hG 3 (by norm_num)).supportHistory ω).native 1 false).search 0).event =
      some (hitTime,0) := by
  filter_upwards [native_contrast G hG 3 (by norm_num)] with ω hc
  let R := (experiment G hG 3 (by norm_num)).supportHistory ω
  let S := R.native 1 false
  apply (native_event_iff (S.search 0) 0).mpr
  refine ⟨?_,hitTime_bounds.2.le,?_,?_,?_,?_⟩
  · rw [S.initial_release]
    exact hitTime_bounds.1.le
  · rw [native_action_guard R rfl,hc hitTime ⟨hitTime_bounds.1.le,hitTime_bounds.2.le⟩,
      at_hit,sub_self]
  · intro t ht htt i
    rw [S.initial_release] at ht
    rw [native_action_guard R rfl,hc t ⟨ht,htt.le.trans hitTime_bounds.2.le⟩]
    exact sub_neg.mpr (before_hit htt)
  · intro i _
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact le_rfl
  · intro i _ _
    exact Fin.zero_le i

end
end MindFormal.CompanionNativeSupport.SingularBoundary
