import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

/-- Uniqueness at zero for a complete, possibly coupled integral system.
The estimate controls the whole vector, not independent held coordinates. -/
theorem homogeneous_integral_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f F : ℝ → E} {H c : ℝ}
    (hf : Continuous f) (hc : 0 ≤ c)
    (hF : IntervalIntegrable F volume 0 H)
    (he : ∀ t ∈ Icc 0 H, f t = ∫ s in (0 : ℝ)..t, F s)
    (hb : ∀ t ∈ Icc 0 H, ‖F t‖ ≤ c * ‖f t‖) :
    ∀ t ∈ Icc 0 H,f t=0 := by
  have hh := le_mul_exp_of_le_add_integral (φ := fun t ↦ ‖f t‖)
    (A := 0) hc hf.norm (fun _ ↦ norm_nonneg _) (by
      intro t ht
      rw [he t ht,zero_add,← intervalIntegral.integral_const_mul]
      apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      apply intervalIntegral.integral_mono_on (μ := volume) ht.1
      · exact (hF.mono_set (by
          rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
          exact Icc_subset_Icc le_rfl ht.2)).norm
      · exact (hf.norm.const_mul c).intervalIntegrable 0 t
      · intro s hs
        exact hb s ⟨hs.1,hs.2.trans ht.2⟩)
  intro t ht
  exact norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hh t ht) (norm_nonneg _))

end
end MindFormal.A595Carried
