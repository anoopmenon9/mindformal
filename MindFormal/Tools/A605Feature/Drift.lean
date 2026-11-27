import MindFormal.Tools.A605Feature.Square
set_option linter.style.header false

/-! The conditional drift sign. Common moving return and loading bounds
remain hypotheses; no expectation or noise-mean conclusion is inserted. -/
namespace MindFormal.A605Feature
noncomputable section
open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem conditional_drift (d base actual : I → ℝ) (ν θ : ℝ)
    (hν : 0 ≤ ν) (hθ : θ ≤ 1)
    (hpattern : ∀ i, actual i = (1 - θ) * base i)
    (hbase : (∑ i, d i * base i) ≤ energy d) :
    (∑ i, 2*ν*d i*(actual i-d i)) ≤ -2*ν*θ*energy d := by
  have hid : (∑ i, 2*ν*d i*(actual i-d i)) =
      2*ν*((1-θ)*(∑ i, d i * base i)-energy d) := by
    unfold energy
    simp only [hpattern]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hid]
  have hh := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hθ)
  nlinarith

end
end MindFormal.A605Feature
