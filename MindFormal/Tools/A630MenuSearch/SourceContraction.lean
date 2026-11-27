import MindFormal.Tools.A630MenuSearch.InputRead
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open GroupsWorld
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- The Hessian contracts against all original common sources. No
off-diagonal covariance is discarded. -/
theorem source_contraction (F : (I → ℝ) → ℝ) (s : I → ℝ) (v : J → I → ℝ) :
    (∑ a, ∑ b, stateSecond F s a b * (∑ j, v j a * v j b)) =
      ∑ j, secondFDeriv F s (v j) (v j) := by
  simp_rw [stateSecond_expansion, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ j, ∑ b, stateSecond F s a b * (v j a * v j b) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ b, stateSecond F s a b * (v j a * v j b) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

end
end MindFormal.A630MenuSearch
