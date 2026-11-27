import MindFormal.Tools.A617Judgment.EpisodeWeightedOccupation
import MindFormal.Tools.A595Paper.RowComparison
import MindFormal.Tools.Corridor
set_option linter.style.header false

/-! Integral comparison for an unreflected relation row. The continuous
innovation stays in the prefix remainder; no derivative or mean of it is used. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem row_prefix_comparison {T B m L : ℝ} (hB : 0 ≤ B) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (e : ℝ → I → ℝ) (he : Continuous e) (g : ℝ → I → ℝ)
    (M : ℝ → Matrix I I ℝ)
    (hi : IntervalIntegrable (fun s ↦ M s *ᵥ e s) volume 0 T)
    (hrow : ∀ s ∈ Icc 0 T, ∀ i, (∑ j, |M s i j|) ≤ L)
    (hprefix : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ B)
    (heq : ∀ t ∈ Icc 0 T, e t = g t - m • ∫ s in 0..t, M s *ᵥ e s) :
    ∀ t ∈ Icc 0 T, ‖e t‖ ≤ B*Real.exp ((m*L)*t) := by
  apply pathwise_integral_gronwall hB (mul_nonneg hm hL) (fun t ↦ ‖e t‖) he.norm
    (fun _ _ ↦ norm_nonneg _)
  intro t ht
  have hit := hi.mono_set (show uIcc 0 t ⊆ uIcc 0 T by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2)
  have hb : ‖∫ s in 0..t, M s *ᵥ e s‖ ≤ L*(∫ s in 0..t, ‖e s‖) := by
    calc
      _ ≤ ∫ s in 0..t, ‖M s *ᵥ e s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in 0..t, L*‖e s‖ := by
        apply intervalIntegral.integral_mono_on ht.1 hit.norm
          ((he.norm.const_mul L).intervalIntegrable 0 t)
        intro s hs
        exact A595Paper.row_operator_bound (M s) (e s) hL
          (hrow s ⟨hs.1,hs.2.trans ht.2⟩)
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [heq t ht]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm]
  have hh := mul_le_mul_of_nonneg_left hb hm
  nlinarith [hprefix t ht]

end
end MindFormal.A617Judgment
