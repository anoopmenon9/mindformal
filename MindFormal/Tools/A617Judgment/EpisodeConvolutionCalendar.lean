import MindFormal.Tools.A617Judgment.EpisodeQueryKernels
set_option linter.style.header false

/-! Exact continuation of exponential filters at a deterministic cut.
The inherited value is retained; there is no reset at replacement. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory

theorem expConv_restart (ν x : ℝ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (a + t)) :
    expConv ν x f (a + t) = expConv ν (expConv ν x f a) (fun s ↦ f (a + s)) t := by
  have h0a : Set.uIcc (0 : ℝ) a ⊆ Set.uIcc (0 : ℝ) (a+t) := by
    rw [uIcc_of_le ha,uIcc_of_le (add_nonneg ha ht)]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right ht)
  have haend : Set.uIcc a (a+t) ⊆ Set.uIcc (0 : ℝ) (a+t) := by
    rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (add_nonneg ha ht)]
    exact Icc_subset_Icc ha le_rfl
  have hw : IntervalIntegrable (fun s ↦ Real.exp (ν*s)*f s) volume 0 (a+t) :=
    hf.continuousOn_mul (by fun_prop)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hw.mono_set h0a) (hw.mono_set haend)
  have hs : (∫ s in a..a+t, Real.exp (ν*s)*f s) =
      Real.exp (ν*a)*(∫ s in 0..t, Real.exp (ν*s)*f (a+s)) := by
    have hshift := intervalIntegral.integral_comp_add_left
      (a := (0 : ℝ)) (b := t) (fun s ↦ Real.exp (ν*s)*f s) a
    rw [add_zero] at hshift
    rw [← hshift]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [mul_add,Real.exp_add]
    ring
  have he : Real.exp (-ν*(a+t)) = Real.exp (-ν*a)*Real.exp (-ν*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold expConv
  rw [← hsplit,hs,he]
  simp only [neg_mul,Real.exp_neg]
  field_simp
  ring

end
end MindFormal.A617Judgment.Episodes
