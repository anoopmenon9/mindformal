import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open Set
open scoped BigOperators
variable {D : Type*} [Fintype D]

theorem absolute_sum (f : D → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ d, AbsolutelyContinuousOnInterval (f d) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ d, f d t) a b := by
  have hs (s : Finset D) : AbsolutelyContinuousOnInterval (fun t ↦ ∑ d ∈ s, f d t) a b := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have hz : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0:ℝ)) (uIcc a b) :=
        contDiff_const.contDiffOn
      simpa only [Finset.sum_empty] using hz.absolutelyContinuousOnInterval
    | @insert d s hd ih =>
      simpa only [Finset.sum_insert hd] using (hf d).fun_add ih
  exact hs Finset.univ

end
end MindFormal.A630MenuSearch
