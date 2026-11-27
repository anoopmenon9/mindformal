import Mathlib.Basic.NNReal.Basic
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set
open scoped NNReal
variable {I : Type*}

theorem phase_bound_real (f : ℝ≥0 → I → ℝ) (a h : ℝ≥0) (b : I → ℝ)
    (hn : ∀ t ∈ Icc a (a + h), ∀ i, |f t i - f a i| ≤ b i) :
    ∀ t ∈ Icc (a : ℝ) (a+h),∀ i,|f t.toNNReal i-f a i| ≤ b i := by
  intro t ht i
  have ht0 : 0 ≤ t := a.coe_nonneg.trans ht.1
  have hcoe := Real.coe_toNNReal t ht0
  have hlo : a ≤ t.toNNReal := by
    apply NNReal.coe_le_coe.mp
    simpa only [hcoe] using ht.1
  have hhi : t.toNNReal ≤ a+h := by
    apply NNReal.coe_le_coe.mp
    simpa only [hcoe,NNReal.coe_add] using ht.2
  exact hn t.toNNReal ⟨hlo,hhi⟩ i

end
end MindFormal.A617Judgment
