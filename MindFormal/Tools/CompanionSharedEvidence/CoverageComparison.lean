import MindFormal.Tools.CompanionSharedEvidence.Coverage

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open scoped BigOperators
namespace FiniteCoverage
variable {Z U : Type*} [Fintype Z]

def kernelTV (M R : FiniteCoverage Z U) (u : U) (z : Z) : ℝ :=
  (∑ z', |M.kernel u z z'-R.kernel u z z'|)/2

theorem weighted_error (weight : Z → ℝ) (nonnegative : ∀ z, 0 ≤ weight z)
    (total : ∑ z, weight z = 1) (f : Z → ℝ) (a : ℝ) (bound : ∀ z, |f z| ≤ a) :
    |∑ z, weight z*f z| ≤ a := by
  calc
    |∑ z, weight z*f z| ≤ ∑ z, |weight z*f z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, weight z*|f z| := by
      apply Finset.sum_congr rfl; intro z _; rw [abs_mul,abs_of_nonneg (nonnegative z)]
    _ ≤ ∑ z, weight z*a := Finset.sum_le_sum
      (fun z _ ↦ mul_le_mul_of_nonneg_left (bound z) (nonnegative z))
    _ = a := by rw [← Finset.sum_mul,total,one_mul]

theorem bounded_expectation (M R : FiniteCoverage Z U) (u : U) (z : Z)
    (v : Z → ℝ) (bounds : ∀ z', 0 ≤ v z' ∧ v z' ≤ 1) :
    |∑ z', (M.kernel u z z'-R.kernel u z z')*v z'| ≤ kernelTV M R u z := by
  have zero : ∑ z', (M.kernel u z z'-R.kernel u z z') = 0 := by
    rw [Finset.sum_sub_distrib,M.stochastic,R.stochastic,sub_self]
  have eq : (∑ z', (M.kernel u z z'-R.kernel u z z')*v z') =
      ∑ z', (M.kernel u z z'-R.kernel u z z')*(v z'-1/2) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,zero,zero_mul,sub_zero]
  rw [eq]
  calc
    |∑ z', (M.kernel u z z'-R.kernel u z z')*(v z'-1/2)| ≤
        ∑ z', |(M.kernel u z z'-R.kernel u z z')*(v z'-1/2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z', |M.kernel u z z'-R.kernel u z z'| * (1/2) := by
      apply Finset.sum_le_sum
      intro z' _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(bounds z').1],
        by linarith [(bounds z').2]⟩) (abs_nonneg _)
    _ = kernelTV M R u z := by rw [← Finset.sum_mul]; dsimp [kernelTV]; ring

theorem plan_simulation (M R : FiniteCoverage Z U) (ε : ℝ) (nonnegative : 0 ≤ ε)
    (sameHit : ∀ z, M.hit z = R.hit z)
    (error : ∀ u z, kernelTV M R u z ≤ ε) (n : ℕ) :
    ∀ z p, |M.evaluate n z p-R.evaluate n z p| ≤ n*ε := by
  induction n with
  | zero => intro z p; simp [evaluate,sameHit]
  | succ n ih =>
    intro z p
    simp only [evaluate,← sameHit z]
    split_ifs
    · simp only [sub_self,abs_zero]; positivity
    · cases command : p.1 with
      | none => simp only [average,sub_self,abs_zero]; positivity
      | some u =>
        let a : Z → ℝ := fun z' ↦ M.evaluate n z' (p.2 z')
        let b : Z → ℝ := fun z' ↦ R.evaluate n z' (p.2 z')
        have first := weighted_error (M.kernel u z) (M.nonnegative u z) (M.stochastic u z)
          (fun z' ↦ a z'-b z') ((n : ℝ)*ε) (fun z' ↦ ih z' (p.2 z'))
        have second := (bounded_expectation M R u z b
          (fun z' ↦ R.evaluate_bounds n z' (p.2 z'))).trans (error u z)
        have eq : (∑ z', M.kernel u z z'*a z')-(∑ z', R.kernel u z z'*b z') =
            (∑ z', M.kernel u z z'*(a z'-b z'))+
              ∑ z', (M.kernel u z z'-R.kernel u z z')*b z' := by
          rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro z' _
          ring
        change |(∑ z', M.kernel u z z'*a z')-(∑ z', R.kernel u z z'*b z')| ≤ _
        rw [eq]
        have bound := (abs_add_le _ _).trans (add_le_add first second)
        push_cast
        linarith

/-- The same physically implementable finite policy family and target are
compared. The one-step TV bound must hold conditionally on every reachable
complete history; it is not an unconditional average over histories. -/
theorem optimum_simulation (M R : FiniteCoverage Z U) (ε : ℝ) (nonnegative : 0 ≤ ε)
    (sameHit : ∀ z, M.hit z = R.hit z)
    (sameFamily : ∀ n z p, M.valid n z p ↔ R.valid n z p)
    (error : ∀ u z, kernelTV M R u z ≤ ε) (n : ℕ) (z : Z) :
    |M.value n z-R.value n z| ≤ min 1 (n*ε) := by
  obtain ⟨p,hp,optimal⟩ := (M.bellman n).2.2 z
  obtain ⟨q,hq,optimal'⟩ := (R.bellman n).2.2 z
  have pbound := (R.bellman n).2.1 z p ((sameFamily n z p).mp hp)
  have qbound := (M.bellman n).2.1 z q ((sameFamily n z q).mpr hq)
  have pprice := plan_simulation M R ε nonnegative sameHit error n z p
  have qprice := plan_simulation M R ε nonnegative sameHit error n z q
  have multi : |M.value n z-R.value n z| ≤ n*ε := by
    rw [abs_le] at pprice qprice ⊢
    rw [optimal] at pprice
    rw [optimal'] at qprice
    constructor <;> linarith
  have mb := (M.bellman n).1 z
  have rb := (R.bellman n).1 z
  exact le_min (abs_le.mpr ⟨by linarith,by linarith⟩) multi

end FiniteCoverage
end
end MindFormal.CompanionSharedEvidence
