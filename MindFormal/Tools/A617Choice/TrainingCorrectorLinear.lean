import MindFormal.Tools.A617Choice.TrainingOccupation

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Matrix A617Judgment.Episodes
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Corrector

theorem solution_add (Q : Generator I) (π : I → ℝ) (ν rate A : ℝ)
    (p q : Quadratic I) :
    Quadratic.solution Q π ν rate A (p + q) =
      Quadratic.solution Q π ν rate A p + Quadratic.solution Q π ν rate A q := by
  have hc : (fun s ↦ Quadratic.constantForce Q ν rate A (p + q) s -
      Quadratic.average Q π ν rate A (p + q)) =
      (fun s ↦ Quadratic.constantForce Q ν rate A p s - Quadratic.average Q π ν rate A p) +
        (fun s ↦ Quadratic.constantForce Q ν rate A q s - Quadratic.average Q π ν rate A q) := by
    funext s
    simp only [Quadratic.constantForce, Quadratic.add_c, Pi.add_apply, Quadratic.xSolve_add,
      Quadratic.average_add]
    ring
  apply Quadratic.ext
  · change Q.centeredSolution π _ = Q.centeredSolution π _ + Q.centeredSolution π _
    rw [hc]
    exact Matrix.mulVec_add _ _ _
  · funext i
    exact Quadratic.xSolve_add Q ν rate A p q i
  · funext i
    exact Quadratic.rSolve_add Q ν rate A p q i
  · funext i j
    exact Quadratic.xxSolve_add Q ν rate p q i j
  · funext i j
    exact Quadratic.rxSolve_add Q ν rate p q i j
  · funext i j
    exact Quadratic.rrSolve_add Q rate p q i j

theorem solution_smul (Q : Generator I) (π : I → ℝ) (ν rate A a : ℝ)
    (p : Quadratic I) :
    Quadratic.solution Q π ν rate A (a • p) = a • Quadratic.solution Q π ν rate A p := by
  have hc : (fun s ↦ Quadratic.constantForce Q ν rate A (a • p) s -
      Quadratic.average Q π ν rate A (a • p)) =
      a • (fun s ↦ Quadratic.constantForce Q ν rate A p s - Quadratic.average Q π ν rate A p) := by
    funext s
    simp only [Quadratic.constantForce, Quadratic.smul_c, Pi.smul_apply, smul_eq_mul,
      Quadratic.xSolve_smul, Quadratic.average_smul]
    ring
  apply Quadratic.ext
  · change Q.centeredSolution π _ = a • Q.centeredSolution π _
    rw [hc]
    exact Matrix.mulVec_smul _ _ _
  · funext i
    exact Quadratic.xSolve_smul Q ν rate A a p i
  · funext i
    exact Quadratic.rSolve_smul Q ν rate A a p i
  · funext i j
    exact Quadratic.xxSolve_smul Q ν rate a p i j
  · funext i j
    exact Quadratic.rxSolve_smul Q ν rate a p i j
  · funext i j
    exact Quadratic.rrSolve_smul Q rate a p i j

theorem normalized_add (Q : Generator I) (π : I → ℝ) (ν rate A : ℝ)
    (p q : Quadratic I) :
    Quadratic.normalizedSolution Q π ν rate A (p + q) =
      Quadratic.normalizedSolution Q π ν rate A p +
        Quadratic.normalizedSolution Q π ν rate A q := by
  unfold Quadratic.normalizedSolution
  rw [solution_add, Quadratic.average_add]
  apply Quadratic.ext
  · funext i
    simp only [Quadratic.center, Quadratic.add_c, Pi.add_apply]
    ring
  all_goals rfl

theorem normalized_smul (Q : Generator I) (π : I → ℝ) (ν rate A a : ℝ)
    (p : Quadratic I) :
    Quadratic.normalizedSolution Q π ν rate A (a • p) =
      a • Quadratic.normalizedSolution Q π ν rate A p := by
  unfold Quadratic.normalizedSolution
  rw [solution_smul, Quadratic.average_smul]
  apply Quadratic.ext
  · funext i
    simp only [Quadratic.center, Quadratic.smul_c, Pi.smul_apply, smul_eq_mul]
    ring
  all_goals rfl

omit [DecidableEq I] in
theorem bound_smul (p : Quadratic I) (A a : ℝ) :
    Quadratic.bound (a • p) A = |a| * Quadratic.bound p A := by
  unfold Quadratic.bound
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [Quadratic.localBound, abs_mul, Finset.mul_sum, mul_add, mul_assoc]

omit [DecidableEq I] in
theorem bound_continuous (p : ℝ → Quadratic I) (A : ℝ)
    (hc : ∀ i, Continuous fun t ↦ (p t).c i)
    (hx : ∀ i j, Continuous fun t ↦ (p t).x i j)
    (hr : ∀ i j, Continuous fun t ↦ (p t).r i j)
    (hxx : ∀ i j k, Continuous fun t ↦ (p t).xx i j k)
    (hrx : ∀ i j k, Continuous fun t ↦ (p t).rx i j k)
    (hrr : ∀ i j k, Continuous fun t ↦ (p t).rr i j k) :
    Continuous fun t ↦ Quadratic.bound (p t) A := by
  unfold Quadratic.bound Quadratic.localBound
  fun_prop

end Corrector
end
end MindFormal.A617Choice.Training
