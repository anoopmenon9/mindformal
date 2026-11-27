import MindFormal.Tools.A617Judgment.AccretiveFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option linter.style.header false

/-! The zero-start averaged learning row is constructed by integrating
its decaying velocity. Both its norm and total velocity cost have the
same coercive bound, without a normality assumption. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def learningVelocity (A : E →L[ℝ] E) (m : ℝ) (v : E) (t : ℝ) : E :=
  m • decay A (m*t) v

def learningRow (A : E →L[ℝ] E) (m : ℝ) (v : E) (t : ℝ) : E :=
  ∫ s in 0..t, learningVelocity A m v s

theorem learningVelocity_continuous (A : E →L[ℝ] E) (m : ℝ) (v : E) :
    Continuous (learningVelocity A m v) :=
  ((decay_continuous A v).comp (continuous_const.mul continuous_id)).const_smul m

omit [CompleteSpace E] in
@[simp] theorem learningRow_zero (A : E →L[ℝ] E) (m : ℝ) (v : E) :
    learningRow A m v 0 = 0 := by simp [learningRow]

theorem learningRow_on_range (A : E →L[ℝ] E) (m : ℝ) (v : E) (t : ℝ) :
    learningRow A m (A v) t = v-decay A (m*t) v := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ v-decay A (m*u) v)
      (learningVelocity A m (A v) s) s := by
    have he := (decay_hasDerivAt A v (m*s)).scomp s ((hasDerivAt_id s).const_mul m)
    have hh := (hasDerivAt_const s v).sub he
    convert hh using 1
    · funext u
      rfl
    · simp [learningVelocity,decay_commute]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((learningVelocity_continuous A m (A v)).intervalIntegrable 0 t)
  simpa only [learningRow,mul_zero,decay_zero,sub_self,sub_zero] using he

theorem learningVelocity_integral_bound (A : E →L[ℝ] E) {c m : ℝ} (hc : 0 < c)
    (hm : 0 ≤ m) (hA : ∀ v : E,c*‖v‖^2 ≤ ⟪v,A v⟫) (v : E) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, ‖learningVelocity A m v s‖) ≤ ‖v‖/c := by
  have hi : IntervalIntegrable (fun s ↦ m*Real.exp (-c*(m*s))*‖v‖) volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hh : (∫ s in 0..t, ‖learningVelocity A m v s‖) ≤
      ∫ s in 0..t,m*Real.exp (-c*(m*s))*‖v‖ := by
    apply intervalIntegral.integral_mono_on ht
      ((learningVelocity_continuous A m v).norm.intervalIntegrable 0 t) hi
    intro s hs
    simp only [learningVelocity,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm]
    exact (mul_le_mul_of_nonneg_left (decay_contract A c hA v (mul_nonneg hm hs.1)) hm).trans_eq
      (by ring)
  have hd (s : ℝ) : HasDerivAt (fun u ↦ (‖v‖/c)*(1-Real.exp (-c*(m*u))))
      (m*Real.exp (-c*(m*s))*‖v‖) s := by
    have he := (((hasDerivAt_id s).const_mul m).const_mul (-c)).exp
    convert ((hasDerivAt_const s 1).sub he).const_mul (‖v‖/c) using 1
    · rfl
    · dsimp
      field_simp [ne_of_gt hc]
      ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hi
  simp only [mul_zero,Real.exp_zero,sub_self,sub_zero] at he
  rw [he] at hh
  have hnonneg : 0 ≤ ‖v‖/c := div_nonneg (norm_nonneg _) hc.le
  have hexp := Real.exp_pos (-c*(m*t))
  nlinarith

theorem learningRow_bound (A : E →L[ℝ] E) {c m : ℝ} (hc : 0 < c)
    (hm : 0 ≤ m) (hA : ∀ v : E,c*‖v‖^2 ≤ ⟪v,A v⟫) (v : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖learningRow A m v t‖ ≤ ‖v‖/c :=
  (intervalIntegral.norm_integral_le_integral_norm ht).trans
    (learningVelocity_integral_bound A hc hm hA v ht)

end
end MindFormal.A617Judgment
