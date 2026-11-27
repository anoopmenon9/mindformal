import MindFormal.Example.ReceiptTiming.Factored
import MindFormal.Tools.ReceiptTiming.Tube

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set
open scoped NNReal

/-- A single compact-set constant controls all coordinates, all focus values,
and all small epsilon. Delivered quantities, rather than raw primary inputs,
are the independent input coordinates in this estimate. -/
theorem stopped_coefficient_estimate (R : ℝ) :
    ∃ L : ℝ≥0, ∀ (ε : ℝ) (K K₀ : Fin 2 → ℝ) (u u₀ q : Content → ℝ)
      (s r : MindState Content 2 Unit Unit),
      ‖(ε,K,u,q,s)‖≤R → ‖((0:ℝ),K₀,u₀,q,r)‖≤R →
      ‖factoredDrift (ε,K,u,q,s)-factoredDrift (0,K₀,u₀,0,r)‖≤
        L*‖s-r‖+L*(|ε|+‖K-K₀‖+‖u-u₀‖) := by
  obtain ⟨L,hL⟩ := factoredDrift_uniform R
  refine ⟨L,fun ε K K₀ u u₀ q s r hz hw ↦ ?_⟩
  have he : ‖(ε,K,u,q,s)-((0:ℝ),K₀,u₀,q,r)‖≤
      ‖s-r‖+(|ε|+‖K-K₀‖+‖u-u₀‖) := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,
      norm_zero,Real.norm_eq_abs]
    have hε := abs_nonneg ε
    have hK := norm_nonneg (K-K₀)
    have hu := norm_nonneg (u-u₀)
    have hs := norm_nonneg (s-r)
    exact max_le (by linarith) (max_le (by linarith)
      (max_le (by linarith) (max_le (by linarith) (by linarith))))
  rw [← factored_zero_focus K₀ u₀ q 0 r]
  apply (hL _ _ hz hw).trans
  have hh := mul_le_mul_of_nonneg_left he L.coe_nonneg
  simpa only [mul_add] using hh

end
end MindFormal.ReceiptTiming
