import MindFormal.Tools.A617Settling.TubeRecurrence
set_option linter.style.header false

namespace MindFormal.A617Settling
noncomputable section
open scoped NNReal

theorem block_remainder (t : ℝ≥0) : ∃ (n : ℕ) (u : ℝ≥0), u ≤ 4 ∧ t = blockStart n + u := by
  let n := ⌊(t : ℝ) / 4⌋₊
  have hl := Nat.floor_le (by positivity : 0 ≤ (t : ℝ) / 4)
  have hu := Nat.lt_floor_add_one ((t : ℝ) / 4)
  have hs : (blockStart n : ℝ) ≤ t := by
    simp only [blockStart, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    dsimp only [n]
    linarith only [hl]
  let u : ℝ≥0 := ⟨(t : ℝ) - blockStart n, sub_nonneg.mpr hs⟩
  refine ⟨n, u, ?_, ?_⟩
  · change (t : ℝ) - (blockStart n : ℝ) ≤ (4 : ℝ)
    simp only [blockStart, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    dsimp only [n]
    linarith only [hu]
  · apply NNReal.eq
    change (t : ℝ) = (blockStart n : ℝ) + ((t : ℝ) - (blockStart n : ℝ))
    ring

end
end MindFormal.A617Settling
