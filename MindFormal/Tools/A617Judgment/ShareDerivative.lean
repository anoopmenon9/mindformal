import MindFormal.Tools.A617Judgment.ShareBranch
set_option linter.style.header false

namespace MindFormal.A617Judgment.ShareTaylor
noncomputable section
open scoped BigOperators
variable {N : ℕ}

theorem branch_derivative (σ g : ℝ) (a : Fin N → Bool)
    (z : ℝ → Fin N → ℝ) (d : Fin N → ℝ) (t : ℝ)
    (hz : ∀ i, HasDerivAt (fun y ↦ z y i) (d i) t)
    (hP : total σ (z t) ≠ 0) (i : Fin N) :
    HasDerivAt (fun y ↦ branchTarget σ g a (z y) i)
      (if a i then differential σ (z t) d i else 0) t := by
  by_cases ha : a i
  · have hp := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hz j)).const_add σ
    have hh := ((hz i).div hp hP).sub_const g
    convert hh using 1
    · ext y
      simp [branchTarget,ha,total]
    · simp only [ha,ite_true,differential]
      dsimp only [total] at hP ⊢
      field_simp [hP]
  · simpa [branchTarget,ha] using hasDerivAt_const t (0 : ℝ)

end
end MindFormal.A617Judgment.ShareTaylor
