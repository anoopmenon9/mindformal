import MindFormal.Tools.ScalarExit.ScaleChoices
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set
open scoped NNReal

/-- The source's example scale with chi_conf=.4. -/
def sourceScale : ℝ → ℝ := clippedScale (1/5) (5/4)

theorem sourceScale_properties : sourceScale 0=1/2 ∧ sourceScale (1/5)=3/4 ∧
    Monotone sourceScale ∧ (∀ x, sourceScale x ∈ Icc (1/2:ℝ) 1) ∧
    LipschitzWith (5/4) sourceScale := by
  refine ⟨clippedScale_zero (by norm_num),?_,clippedScale_monotone _ (by norm_num),
    clippedScale_range _ _,?_⟩
  · norm_num [sourceScale,clippedScale]
  · have h : LipschitzWith (5/4) (fun x : ℝ ↦ 3/4+(5/4)*(x-1/5)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq,Real.dist_eq]
      have he : (3/4+(5/4)*(x-1/5))-(3/4+(5/4)*(y-1/5))=(5/4:ℝ)*(x-y) := by ring
      rw [he,abs_mul]
      norm_num
    exact (h.const_min 1).const_max (1/2)

theorem sourceScale_bin :
    Icc (sourceScale (1/5)-(2*(5/4:ℝ)*(1/1000)+1/1000))
      (sourceScale (1/5)+(2*(5/4:ℝ)*(1/1000)+1/1000)) ⊆ Ioo (7/10:ℝ) (8/10) := by
  rw [sourceScale_properties.2.1]
  intro x hx
  constructor <;> linarith [hx.1,hx.2]

end
end MindFormal.ScalarExit
