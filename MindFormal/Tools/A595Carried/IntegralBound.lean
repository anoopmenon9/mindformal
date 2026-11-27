import MindFormal.Tools.A595Carried.HomogeneousIntegral

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

theorem integral_norm_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f F : ℝ → E} {H c A : ℝ}
    (hf : Continuous f) (hc : 0 ≤ c)
    (hF : IntervalIntegrable F volume 0 H)
    (he : ∀ t ∈ Icc 0 H, f t = f 0 + ∫ s in (0 : ℝ)..t, F s)
    (h0 : ‖f 0‖ ≤ A) (hb : ∀ t ∈ Ioo 0 H, ‖F t‖ ≤ c * ‖f t‖) :
    ∀ t ∈ Icc 0 H, ‖f t‖ ≤ A*Real.exp (c*t) := by
  apply le_mul_exp_of_le_add_integral hc hf.norm (fun _ ↦ norm_nonneg _)
  intro t ht
  have hi := hF.mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2)
  calc
    ‖f t‖ ≤ ‖f 0‖+‖∫ s in (0 : ℝ)..t,F s‖ := by rw [he t ht]; exact norm_add_le _ _
    _ ≤ A+∫ s in (0 : ℝ)..t,‖F s‖ :=
      add_le_add h0 (intervalIntegral.norm_integral_le_integral_norm ht.1)
    _ ≤ A+c*∫ s in (0 : ℝ)..t,‖f s‖ := by
      rw [← intervalIntegral.integral_const_mul]
      exact add_le_add_right (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) ht.1 hi.norm
        ((hf.norm.const_mul c).intervalIntegrable 0 t)
        (fun s hs ↦ hb s ⟨hs.1,hs.2.trans_le ht.2⟩)) A

end
end MindFormal.A595Carried
