import MindFormal.Chapters.Ch12.CalibrationTransfer.Signed
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open CalibrationScale CalibrationTransfer
open scoped BigOperators

/-- One positive cutoff, one fixed unit and one fixed rare-event support.
Only the other content's support changes. The reverse example includes
both an active under-read and a clipped under-read. These are labelled
settled activity comparisons; no acquisition or noisy law is asserted. -/
theorem positive_cutoff_countercases :
    let g : ℝ := 1 / 20
    let χ : ℝ := 1 / 2
    let p : ℝ := 1 / 10
    let Z := fun (c : ℝ) (b : Bool) ↦ if b then (1 : ℝ) else c
    0 < g ∧ g < 1 ∧ 0 < χ ∧ 0 < p ∧ p < 1 / 2 ∧
      normalizedTarget 1 g (Z 0) true / χ > p ∧
      normalizedTarget 1 g (Z 8) true / χ = p ∧
      normalizedTarget 1 g (Z 10) true / χ < p ∧
      0 < normalizedTarget 1 g (Z 10) true ∧
      normalizedTarget 1 g (Z 18) true / χ < p ∧
      normalizedTarget 1 g (Z 18) true = 0 := by
  norm_num [normalizedTarget, pool]

end
end MindFormal.A617Judgment
