import MindFormal.Tools.Corridor

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped Topology
variable {I : Type*} [Fintype I]

/-- The unreflected integral estimate used for III. The error norm is
only over one element's values; physical activity reflection is handled
before this lemma, and introduces no factor two here. -/
theorem value_integral_error {H z L D : ℝ}
    (hH : 0 ≤ H) (hz : 0 ≤ z) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (v vb w f fb : ℝ → I → ℝ)
    (hvc : Continuous v) (hvbc : Continuous vb)
    (hf : IntervalIntegrable f volume 0 H) (hfb : IntervalIntegrable fb volume 0 H)
    (hv : ∀ t ∈ Icc 0 H, v t = v 0 + (∫ s in (0 : ℝ)..t, f s) + w t)
    (hvb : ∀ t ∈ Icc 0 H, vb t = v 0 + ∫ s in (0 : ℝ)..t, fb s)
    (hw : ∀ t ∈ Icc 0 H, ‖w t‖ ≤ z)
    (hff : ∀ t ∈ Icc 0 H, ‖f t - fb t‖ ≤ L * ‖v t - vb t‖ + D) :
    ∀ t ∈ Icc 0 H, ‖v t - vb t‖ ≤ (z + D * H) * Real.exp (L * t) := by
  apply pathwise_integral_gronwall (by positivity : 0 ≤ z + D * H) hL
    (fun t ↦ ‖v t - vb t‖) (hvc.sub hvbc).norm (fun _ _ ↦ norm_nonneg _)
  intro t ht
  have hs : uIcc (0 : ℝ) t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl ht.2
  have hfit := hf.mono_set hs
  have hfbt := hfb.mono_set hs
  have heq : v t - vb t = (∫ s in (0 : ℝ)..t, f s - fb s) + w t := by
    rw [hv t ht, hvb t ht, intervalIntegral.integral_sub hfit hfbt]
    abel
  have hi : ‖∫ s in (0 : ℝ)..t, f s - fb s‖ ≤
      L * (∫ s in (0 : ℝ)..t, ‖v s - vb s‖) + D * t := by
    have hb := (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 (hfit.sub hfbt).norm
        ((hvc.sub hvbc).norm.const_mul L |>.add continuous_const |>.intervalIntegrable 0 t)
        (fun s hs' ↦ hff s ⟨hs'.1, hs'.2.trans ht.2⟩))
    simp only [Pi.add_apply, Pi.sub_apply] at hb
    have hlin : IntervalIntegrable (fun s ↦ L * ‖v s - vb s‖) volume 0 t :=
      ((hvc.sub hvbc).norm.const_mul L).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hlin intervalIntegrable_const] at hb
    simpa only [
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm t D] using hb
  have hh := (norm_add_le _ _).trans (add_le_add hi (hw t ht))
  rw [← heq] at hh
  nlinarith [mul_le_mul_of_nonneg_left ht.2 hD]

end
end MindFormal.A695LearningValue
