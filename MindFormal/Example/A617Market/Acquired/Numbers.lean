import MindFormal.Example.A617Market.Acquired.JointCase
import MindFormal.Example.ReceiptTiming.Numbers

set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.A617Market.Acquired
noncomputable section
open MindFormal.ReceiptTiming

theorem acquired_reference_bounds :
    (-54038/100000:ℝ) < acquiredReferenceApproval ∧
      acquiredReferenceApproval < -54037/100000 := by
  let q := Real.exp (-4/5:ℝ)
  have hq : (44932896/100000000:ℝ) < q ∧ q < 44932897/100000000 :=
    exp_four_fifths_bounds
  have he₂ : Real.exp (-8/5:ℝ) = q^2 := by
    dsimp [q]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have he₄ : Real.exp (-16/5:ℝ) = q^4 := by
    rw [show (-16/5:ℝ)=(-8/5)+(-8/5) by ring,Real.exp_add,he₂]
    ring
  have hq₂ : (44932896/100000000:ℝ)^2 < q^2 ∧
      q^2 < (44932897/100000000:ℝ)^2 := by
    constructor <;> nlinarith [sq_nonneg (q-44932896/100000000),
      sq_nonneg (q-44932897/100000000)]
  have hq₄ : (44932896/100000000:ℝ)^4 < q^4 ∧
      q^4 < (44932897/100000000:ℝ)^4 := by
    constructor <;> nlinarith [sq_nonneg (q^2-(44932896/100000000:ℝ)^2),
      sq_nonneg (q^2-(44932897/100000000:ℝ)^2)]
  unfold acquiredReferenceApproval
  simp only [neg_div] at he₂ he₄
  rw [he₂,he₄]
  constructor <;> nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2]

end
end MindFormal.A617Market.Acquired
