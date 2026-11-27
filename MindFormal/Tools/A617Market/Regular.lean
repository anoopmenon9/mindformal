import MindFormal.Tools.A617Market.WholeBudget
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Convex.Function
import Mathlib.GroupTheory.Perm.Fin

set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set Filter
open scoped Topology BigOperators
variable {C : Type*} [Fintype C]
attribute [local instance] Classical.decEq

theorem linearJudgment_continuous (w : C → ℝ) : Continuous (linearJudgment w) := by
  unfold linearJudgment
  fun_prop

theorem linearJudgment_combination (w x y : C → ℝ) (a b : ℝ) :
    linearJudgment w (a • x+b • y)=a*linearJudgment w x+b*linearJudgment w y := by
  simp only [linearJudgment,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

theorem linearJudgment_convex (w : C → ℝ) (c : ℝ) :
    Convex ℝ {z | z ∈ nonnegativeBundles ∧ c ≤ linearJudgment w z} := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro j
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · rw [linearJudgment_combination]
    calc
      c = a*c+b*c := by rw [← add_mul,hab,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)

/-- A positive own coefficient gives relative local nonsatiation on the
entire nonnegative bundle domain, including its boundary. -/
theorem linearJudgment_nonsatiated (w : C → ℝ) (i : C) (hi : 0 < w i) :
    MarketComparisonMath.LocallyNonsatiated (linearOrder w) nonnegativeBundles := by
  intro x hx U hU
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let y : C → ℝ := fun j ↦ x j+(δ/2)*unitBundle i j
  have hy : y ∈ nonnegativeBundles := by
    intro j
    dsimp [y,unitBundle]
    split_ifs <;> linarith [hx j]
  have hd : dist y x ≤ δ/2 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ δ/2)).mpr
    intro j
    simp only [Pi.sub_apply,y,add_sub_cancel_left,Real.norm_eq_abs,unitBundle]
    split_ifs
    · simpa only [mul_one,abs_of_pos (by positivity : (0:ℝ) < δ/2)] using
        (le_rfl : δ/2 ≤ δ/2)
    · simp only [mul_zero,abs_zero]
      positivity
  have he : linearJudgment w y=linearJudgment w x+(δ/2)*w i := by
    simp only [linearJudgment,y,mul_add,Finset.sum_add_distrib,unitBundle,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  have hg : linearJudgment w x < linearJudgment w y := by
    rw [he]
    exact lt_add_of_pos_right _ (mul_pos (by positivity) hi)
  refine ⟨y,hy,hball ⟨lt_of_le_of_lt hd (by linarith),hy⟩,hg.le,not_le.mpr hg⟩

theorem cycle_has_no_fixed {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : finRotate N i ≠ i := by
  have hi : i ∈ (finRotate N).support := by
    rw [support_finRotate_of_le hN]
    exact Finset.mem_univ _
  exact Equiv.Perm.mem_support.mp hi

end
end MindFormal.A617Market
