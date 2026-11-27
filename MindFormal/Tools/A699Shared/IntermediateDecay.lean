import Mathlib
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- Rational enclosures of the three exact exponentials in CC5's
intermediate dose. These are Taylor remainder proofs, not numerical
approximations or oracle facts. -/
theorem intermediate_decay_bounds :
    (58/100 : ℝ) < Real.exp (-27/50) ∧ Real.exp (-27/50) < 59/100 ∧
    (56/100 : ℝ) < Real.exp (-72/125) ∧ Real.exp (-72/125) < 57/100 ∧
    (96/100 : ℝ) < Real.exp (-9/250) ∧ Real.exp (-9/250) < 97/100 := by
  have hr := Real.exp_bound (x := (-27/50 : ℝ)) (by norm_num) (n := 8) (by norm_num)
  have hk := Real.exp_bound (x := (-72/125 : ℝ)) (by norm_num) (n := 8) (by norm_num)
  have hs := Real.exp_bound (x := (-9/250 : ℝ)) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hr hk hs
  rcases abs_le.mp hr with ⟨hr₁,hr₂⟩
  rcases abs_le.mp hk with ⟨hk₁,hk₂⟩
  rcases abs_le.mp hs with ⟨hs₁,hs₂⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

end
end MindFormal.A699Shared
