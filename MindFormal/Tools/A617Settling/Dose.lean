import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
set_option linter.style.header false

/-! The deterministic dose calculation underlying ST10. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory Filter

theorem interval_dose {d : ℝ → ℝ} {T a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hi : IntervalIntegrable d volume 0 T)
    (h0 : ∀ t ∈ Icc 0 T, 0 ≤ d t)
    (hc : ∀ t ∈ Icc a b, c ≤ d t) :
    c * (b - a) ≤ ∫ t in (0 : ℝ)..T, d t := by
  have his : IntervalIntegrable d volume a b := hi.mono_set (by
    rw [uIcc_of_le (ha.trans (hab.trans hb)), uIcc_of_le hab]
    exact Icc_subset_Icc ha hb)
  calc
    c * (b - a) = ∫ _ in a..b, c := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ t in a..b, d t :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const his hc
    _ ≤ ∫ t in (0 : ℝ)..T, d t := by
      apply intervalIntegral.integral_mono_interval ha hab hb ?_ hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact h0 t ⟨ht.1.le, ht.2⟩

end
end MindFormal.A617Settling
