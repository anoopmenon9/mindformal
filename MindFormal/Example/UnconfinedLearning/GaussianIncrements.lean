import MindFormal.Example.UnconfinedLearning.Construction
set_option linter.style.header false

/-! ST14 on the constructed source run, with the original source basis.
Constant loading is this example's explicit choice.
-/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Variance of the unnormalized contrast over duration t. -/
def contrastVariance (ε : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  NNReal.mk (5 * ε^2 * t / 4) (by positivity)

theorem contrast_increment_law (ε : ℝ) (G : EquationGround Ω Coord) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ ε * Real.sqrt (5/4:ℝ) *
      (brownian G (s+t) ω - brownian G s ω))
      (gaussianReal 0 (contrastVariance ε t)) G.μ := by
  have h := gaussianReal_const_mul ((brownian_law G).hasLaw_sub (s+t) s)
    (ε * Real.sqrt (5/4:ℝ))
  rw [mul_zero] at h
  convert h using 1
  congr 1
  apply NNReal.eq
  change 5 * ε^2 * (t:ℝ) / 4 =
    (ε * Real.sqrt (5/4:ℝ))^2 * |((s:ℝ)+(t:ℝ))-(s:ℝ)|
  rw [add_sub_cancel_left, abs_of_nonneg t.coe_nonneg, mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/4)]
  ring

theorem contrast_increment_fresh (ε : ℝ) (G : EquationGround Ω Coord) (s t : ℝ≥0)
    (φ : Ω → ℝ) (hφ : Measurable[G.filtration s] φ) :
    IndepFun φ (fun ω ↦ ε * Real.sqrt (5/4:ℝ) *
      (brownian G (s+t) ω - brownian G s ω)) G.μ := by
  exact (brownian_fresh G s t φ hφ).comp measurable_id (by fun_prop)

/-- The native contrast increment has its precise Gaussian distribution;
the path identity is simultaneous at all nonnegative real times. -/
theorem native_increment_law (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ contrast ((global ε hε G hG ω).state (s+t)) -
      contrast ((global ε hε G hG ω).state s))
      (gaussianReal 0 (contrastVariance ε t)) G.μ := by
  apply (contrast_increment_law ε G s t).congr
  filter_upwards [ae_global_identification ε hε G hG] with ω hi
  rw [← NNReal.coe_add, hi.1 (↑(s+t : ℝ≥0)) (s+t).coe_nonneg, hi.1 s s.coe_nonneg]
  simp only [Real.toNNReal_coe]
  ring

theorem native_increment_fresh (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s t : ℝ≥0)
    (φ : Ω → ℝ) (hφ : Measurable[G.filtration s] φ) :
    IndepFun φ (fun ω ↦ contrast ((global ε hε G hG ω).state (s+t)) -
      contrast ((global ε hε G hG ω).state s)) G.μ := by
  apply (contrast_increment_fresh ε G s t φ hφ).congr ae_eq_rfl
  filter_upwards [ae_global_identification ε hε G hG] with ω hi
  rw [← NNReal.coe_add, hi.1 (↑(s+t : ℝ≥0)) (s+t).coe_nonneg, hi.1 s s.coe_nonneg]
  simp only [Real.toNNReal_coe]
  ring

end
end MindFormal.UnconfinedLearning
