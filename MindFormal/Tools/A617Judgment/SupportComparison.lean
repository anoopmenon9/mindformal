import MindFormal.Tools.A617Judgment.EpisodeWeightedOccupation
import MindFormal.Tools.Corridor
set_option linter.style.header false

/-! The nonlinear slow comparison in S17. The local forcing discrepancy,
the centered coefficient integrals and the original innovation are kept
separate. No differentiability of the magnitude clip is used. -/
namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem nonlinear_acquisition_comparison {T L G J b : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hG : 0 ≤ G) (hJ : 0 ≤ J) (hb : 0 ≤ b)
    (e f r n : ℝ → E) (he : Continuous e)
    (hf : IntervalIntegrable f volume 0 T)
    (hlocal : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ L * ‖e t‖ + G)
    (hcentered : ∀ t ∈ Icc 0 T, ‖r t‖ ≤ J)
    (hnoise : ∀ t ∈ Icc 0 T, ‖n t‖ ≤ b)
    (hidentity : ∀ t ∈ Icc 0 T, e t = (∫ s in 0..t, f s) + r t + n t) :
    ∀ t ∈ Icc 0 T, ‖e t‖ ≤ (T*G+J+b)*Real.exp (L*t) := by
  have hB : 0 ≤ T*G+J+b := by positivity
  apply pathwise_integral_gronwall hB hL (fun t ↦ ‖e t‖) he.norm
    (fun _ _ ↦ norm_nonneg _)
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  have hit := hf.mono_set hsub
  have hi : IntervalIntegrable (fun s ↦ L*‖e s‖+G) volume 0 t :=
    ((he.norm.const_mul L).add continuous_const).intervalIntegrable 0 t
  have hbound : ‖∫ s in 0..t, f s‖ ≤ L*(∫ s in 0..t, ‖e s‖)+t*G := by
    calc
      _ ≤ ∫ s in 0..t, ‖f s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in 0..t, L*‖e s‖+G := by
        apply intervalIntegral.integral_mono_on ht.1 hit.norm hi
        intro s hs
        exact hlocal s ⟨hs.1,hs.2.trans ht.2⟩
      _ = _ := by
        rw [intervalIntegral.integral_add ((he.norm.const_mul L).intervalIntegrable 0 t)
          intervalIntegrable_const,intervalIntegral.integral_const_mul]
        simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [hidentity t ht]
  have hn := (norm_add_le ((∫ s in 0..t, f s)+r t) (n t)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hTG := mul_le_mul_of_nonneg_right ht.2 hG
  linarith [hcentered t ht,hnoise t ht]

end
end MindFormal.A617Judgment.SupportLearning
