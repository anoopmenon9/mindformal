import MindFormal.Chapters.Ch10.WriterBudget
set_option linter.style.header false

/-! NG1.6 at exactly its held scalar scope. -/
namespace MindFormal.Logic
noncomputable section

theorem held_link_negative_after_zero (F K w₀ : ℝ)
    (hF : F < 0) (hK : 0 < K) (hw : 0 ≤ w₀) (t : ℝ)
    (ht : Real.log (1 + K * w₀ / (-F)) / K < t) :
    F / K + (w₀ - F / K) * Real.exp (-K * t) < 0 := by
  have hf : F / K < 0 := div_neg_of_neg_of_pos hF hK
  have hp : 0 < w₀ - F / K := by linarith
  have he : Real.exp (-K * t) <
      Real.exp (-K * (Real.log (1 + K * w₀ / (-F)) / K)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hz := held_link_zero F K w₀ hF hK hw
  have hm := mul_lt_mul_of_pos_left he hp
  linarith

end
end MindFormal.Logic
