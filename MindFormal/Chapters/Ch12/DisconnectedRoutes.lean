import MindFormal.Chapters.Ch12.NumericalSearch
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.Judgment
noncomputable section
open Set

/-- A nonzero matrix-power coefficient has a directed walk of nonzero
edges. This remains true even when cancellation is possible. -/
theorem power_nonzero_reachable {A : Type*} [Fintype A] [DecidableEq A]
    (R : Matrix A A ℝ) (k : ℕ) (i a : A) (h : (R^k) i a ≠ 0) :
    Relation.ReflTransGen (fun j l ↦ R l j ≠ 0) a i := by
  induction k generalizing i with
  | zero =>
    by_cases he : i=a
    · subst i; exact Relation.ReflTransGen.refl
    · simp [he] at h
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply] at h
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hf := (mul_ne_zero_iff.mp hj)
    exact (ih j hf.2).tail hf.1

/-- Every order of the held chain expansion vanishes across a missing
route, including order zero. No activity is thereby asserted to vanish. -/
theorem disconnected_powers {A : Type*} [Fintype A] [DecidableEq A]
    (R : Matrix A A ℝ) (a i : A)
    (missing : ¬ Relation.ReflTransGen (fun j l ↦ R l j ≠ 0) a i) :
    ∀ k, (R^k) i a=0 := by
  intro k
  by_contra hn
  exact missing (power_nonzero_reachable R k i a hn)

end
end MindFormal.Judgment
