import MindFormal.Tools.AstraCarried.IntegralStability

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory

/-- Exact ordinary integral on a carried finite window. All preceding
forcing has already contributed to `w c`; no initial state is supplied anew. -/
theorem integral_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hH : c + L ≤ H)
    (w f : ℝ → E) (hf : IntervalIntegrable f volume 0 H)
    (he : ∀ t ∈ Icc 0 H, w t = w 0 + ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Icc 0 L, w (c + t) = w c + ∫ s in (0 : ℝ)..t, f (c + s) := by
  intro t ht
  have hcH : c ≤ H := by linarith
  have hct : c + t ∈ Icc 0 H := ⟨add_nonneg hc ht.1, by linarith [ht.2]⟩
  have h0H : 0 ≤ H := hc.trans hcH
  have hic : IntervalIntegrable f volume 0 c := hf.mono_set (by
    rw [uIcc_of_le hc, uIcc_of_le h0H]
    exact Icc_subset_Icc le_rfl hcH)
  have hit : IntervalIntegrable f volume c (c + t) := hf.mono_set (by
    rw [uIcc_of_le (by linarith [ht.1] : c ≤ c + t), uIcc_of_le h0H]
    exact Icc_subset_Icc hc hct.2)
  rw [intervalIntegral.integral_comp_add_left, add_zero, he _ hct, he c ⟨hc, hcH⟩]
  rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals hic hit]

end
end MindFormal.AstraCarried
