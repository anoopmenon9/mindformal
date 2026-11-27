import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace MindFormal.A695LearningValue
open Set MeasureTheory

theorem constant_integral_error_Ioo {f : ℝ → ℝ} {a b c E : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hb : ∀ s ∈ Ioo a b, |f s - c| ≤ E) :
    |(∫ s in a..b,f s)-(b-a)*c| ≤ E*(b-a) := by
  have he : (∫ s in a..b,f s)-(b-a)*c = ∫ s in a..b,f s-c := by
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const,
      intervalIntegral.integral_const]
    rfl
  rw [he]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (f := fun s ↦ f s-c) (C := E) (a := a) (b := b) (by
      filter_upwards [volume.ae_ne b] with s hsb hs
      rw [uIoc_of_le hab] at hs
      exact hb s ⟨hs.1,lt_of_le_of_ne hs.2 hsb⟩)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using hh

end MindFormal.A695LearningValue
