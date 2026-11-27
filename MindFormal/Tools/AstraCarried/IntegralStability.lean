import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory

/-- A complete finite-calendar L¹ defect is paid once. This comparison
requires equations for both full banks; endpoint matrices are not inputs. -/
theorem integral_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H L D : ℝ} (hL : 0 ≤ L)
    (w v f g : ℝ → E) (d : ℝ → ℝ) (hw : Continuous w) (hv : Continuous v)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (hd : IntervalIntegrable d volume 0 H)
    (hweq : ∀ t ∈ Icc 0 H, w t = w 0 + ∫ s in (0 : ℝ)..t, f s)
    (hveq : ∀ t ∈ Icc 0 H, v t = v 0 + ∫ s in (0 : ℝ)..t, g s)
    (hdefect : ∀ t ∈ Icc 0 H, ‖f t - g t‖ ≤ L * ‖w t - v t‖ + d t)
    (hbill : ∀ t ∈ Icc 0 H, (∫ s in (0 : ℝ)..t, d s) ≤ D) :
    ∀ t ∈ Icc 0 H, ‖w t - v t‖ ≤ (‖w 0 - v 0‖ + D) * Real.exp (L * t) := by
  apply le_mul_exp_of_le_add_integral hL (hw.sub hv).norm (fun _ ↦ norm_nonneg _)
  intro t ht
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  have hft := hf.mono_set hsub
  have hgt := hg.mono_set hsub
  have hdt := hd.mono_set hsub
  have hwt : IntervalIntegrable (fun s ↦ L * ‖w s - v s‖) volume 0 t :=
    (continuous_const.mul (hw.sub hv).norm).intervalIntegrable 0 t
  have heq : w t - v t = w 0 - v 0 + ∫ s in (0 : ℝ)..t, f s - g s := by
    rw [intervalIntegral.integral_sub hft hgt, hweq t ht, hveq t ht]
    abel
  have hi : (∫ s in (0 : ℝ)..t, ‖f s - g s‖) ≤
      ∫ s in (0 : ℝ)..t, L * ‖w s - v s‖ + d s := by
    apply intervalIntegral.integral_mono_on ht.1 (hft.sub hgt).norm (hwt.add hdt)
    exact fun s hs ↦ hdefect s ⟨hs.1, hs.2.trans ht.2⟩
  rw [intervalIntegral.integral_add hwt hdt,
    intervalIntegral.integral_const_mul] at hi
  calc
    _ = ‖w 0 - v 0 + ∫ s in (0 : ℝ)..t, f s - g s‖ := congrArg norm heq
    _ ≤ ‖w 0 - v 0‖ + ‖∫ s in (0 : ℝ)..t, f s - g s‖ := norm_add_le _ _
    _ ≤ ‖w 0 - v 0‖ + ∫ s in (0 : ℝ)..t, ‖f s - g s‖ :=
      add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1)
    _ ≤ ‖w 0 - v 0‖ + (L * (∫ s in (0 : ℝ)..t, ‖w s - v s‖) +
        ∫ s in (0 : ℝ)..t, d s) := add_le_add le_rfl hi
    _ ≤ _ := by
      simp only [Pi.sub_apply]
      linarith [hbill t ht]

end
end MindFormal.AstraCarried
