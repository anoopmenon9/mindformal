import Mathlib
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory

theorem integral_between {f : ℝ → ℝ} {t lo hi : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable f volume 0 t)
    (hb : ∀ s ∈ Ioo 0 t, lo ≤ f s ∧ f s ≤ hi) :
    lo * t ≤ (∫ s in (0 : ℝ)..t, f s) ∧ (∫ s in (0 : ℝ)..t, f s) ≤ hi * t := by
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo ht
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ lo) volume 0 t)
    hint (fun s hs ↦ (hb s hs).1)
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo ht hint
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ hi) volume 0 t)
    (fun s hs ↦ (hb s hs).2)
  constructor
  · simpa [mul_comm] using hl
  · simpa [mul_comm] using hh

end
end MindFormal.A640ImaginedGoal
