import MindTag
import MindFormal.Chapters.Ch17.Messages

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open FiniteDecision
open scoped BigOperators

def privateSimulation {Θ M O : Type*} (S : Θ → M → ℝ) (G : M → O → ℝ)
    (report : Θ) (m : M) (o : O) : ℝ := S report m*G m o

/-- MC1.13's private committed simulation, with original feasible message
and outcome menus. G depends only on the original message, so the receiver
obtains no direct report or additional information. U is the true type's
utility on the full scored outcome, including message costs, timing and
transfers; every imitated original message is in this feasible menu.
H: the original strategy is optimal against every feasible mixture at
those true-type costs. C: the simulated joint law has the original message
marginal and original conditional continuation, its outcome law is the
original mixture, and no false report improves true-type expected utility.
This held strategic corner asserts no acquisition or native truthful act. -/
@[clause "21.11" 28]
theorem result_21_11_28_L645 {Θ M O : Type*} [Fintype M] [Fintype O]
    (S : Θ → M → ℝ) (G : M → O → ℝ) (U : Θ → O → ℝ)
    (hS : ∀ θ,Probability (S θ)) (hG : ∀ m,Probability (G m))
    (feasible : Θ → M → Prop)
    (imitation : ∀ θ report m,0 < S report m → feasible θ m)
    (optimal : ∀ θ m,feasible θ m →
      mean (G m) (U θ) ≤ mean (S θ) (fun d ↦ mean (G d) (U θ))) :
    let F := fun report o ↦ ∑ m,privateSimulation S G report m o
    (∀ report,Probability (F report)) ∧
    (∀ report m,(∑ o,privateSimulation S G report m o)=S report m) ∧
    (∀ report m,0 < S report m → ∀ o,
      privateSimulation S G report m o/S report m=G m o) ∧
    (∀ θ o,F θ o=∑ m,S θ m*G m o) ∧
    (∀ θ report,mean (F report) (U θ)=
      mean (S report) (fun m ↦ mean (G m) (U θ))) ∧
    ∀ θ report,mean (F report) (U θ) ≤ mean (F θ) (U θ) := by
  dsimp only
  have expected (θ report : Θ) : mean (fun o ↦ ∑ m,privateSimulation S G report m o) (U θ)=
      mean (S report) (fun m ↦ mean (G m) (U θ)) := by
    simp only [mean,privateSimulation,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  refine ⟨?_,?_,?_,fun _ _ ↦ rfl,expected,?_⟩
  · intro report
    constructor
    · intro o
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg ((hS report).1 m) ((hG m).1 o)
    · simp only [privateSimulation]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,(hG _).2,mul_one,(hS report).2]
  · intro report m
    simp only [privateSimulation,← Finset.mul_sum,(hG m).2,mul_one]
  · intro report m hm o
    change S report m*G m o/S report m=G m o
    field_simp
  · intro θ report
    rw [expected,expected]
    calc
      _ ≤ ∑ m,S report m*mean (S θ) (fun d ↦ mean (G d) (U θ)) := by
        apply Finset.sum_le_sum
        intro m _
        by_cases hz : S report m=0
        · simp only [hz,zero_mul,le_refl]
        · exact mul_le_mul_of_nonneg_left
            (optimal θ m (imitation θ report m (by have := (hS report).1 m; positivity)))
            ((hS report).1 m)
      _ = _ := by rw [← Finset.sum_mul,(hS report).2,one_mul]

end
end MindFormal.A641Awareness
