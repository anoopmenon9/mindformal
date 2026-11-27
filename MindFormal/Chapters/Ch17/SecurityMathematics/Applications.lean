import MindFormal.Chapters.Ch17.SecurityMathematics.Conditional
import MindFormal.Run.EncounterKernel
set_option linter.style.header false

namespace MindFormal.Security
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- SD26/27 applied to the executed conditional randomization: any joint
opponent choice is allowed, with internal opponent correlation retained.
Only its conditional independence from the focal choice is required. -/
theorem executed_security {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (pay : A → B → ℝ) (p : A → ℝ)
    (q : B → ℝ) (hq : FiniteDecision.Probability q) (joint : A → B → ℝ)
    (independent : ∀ a b, joint a b = p a * q b)
    (columns : ∀ b, value pay ≤ column pay p b) :
    value pay ≤ ∑ a, ∑ b, joint a b * pay a b := by
  rw [independent_payment pay p q joint independent]
  exact (protects_iff pay p (value pay)).mpr ((le_worst_iff _ _ _).mpr columns) q hq

/-- SD28 protects actual payment including the complete processing bill.
The same bound holds for every joint opponent mixture; a forecast error
is absent because every column is priced in the security calculation. -/
theorem robust_payment {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (pay estimate : A → B → ℝ) (candidate actual : A → ℝ)
    (hc : FiniteDecision.Probability candidate) (ha : FiniteDecision.Probability actual)
    (εpay δalg R εact Cproc cost : ℝ)
    (tableError : ∀ a b, |estimate a b - pay a b| ≤ εpay)
    (algorithm : value estimate - δalg ≤ worst estimate candidate)
    (range : ∀ b a c, |pay a b - pay c b| ≤ R)
    (readError : tv actual candidate ≤ εact) (hR : 0 ≤ R) (processing : cost ≤ Cproc)
    (q : B → ℝ) (hq : FiniteDecision.Probability q) (joint : A → B → ℝ)
    (independent : ∀ a b, joint a b = actual a * q b) :
    value pay - 2*εpay - δalg - R*εact - Cproc ≤
      (∑ a, ∑ b, joint a b * pay a b) - cost := by
  rw [independent_payment pay actual q joint independent]
  have hw := robustness pay estimate candidate actual hc ha εpay δalg R εact Cproc cost
    tableError algorithm range readError hR processing
  have hp := (protects_iff pay actual (worst pay actual)).mpr le_rfl q hq
  linarith

/-- SD31 at an invariant encounter law (also applicable to a proved
invariant observable quotient). The same native mark kernel is integrated
against the actual entering law. Positive free mass is the conditioning
hold. No invariant law is constructed and no conditional security is
inferred from this marginal test. All no-act/default marks remain in R. -/
theorem settled_free_test {Z R A B : Type*} [MeasurableSpace Z]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (π : Measure Z) [IsProbabilityMeasure π] (P : Kernel Z Z) [IsMarkovKernel P]
    (invariant : P ∘ₘ π = π) (K : Kernel Z R) [IsMarkovKernel K]
    (free : R → Bool) (act : R → A) (pay : A → B → ℝ)
    (positive : 0 < (MarkedMass.ofLaw (K ∘ₘ π) id measurable_id).accepted free) :
    let M := MarkedMass.ofLaw (K ∘ₘ π) id measurable_id
    let Mnext := MarkedMass.ofLaw (K ∘ₘ (P ∘ₘ π)) id measurable_id
    Mnext = M ∧ FiniteDecision.Probability (M.price free act) ∧
      ((∀ q, FiniteDecision.Probability q → value pay ≤ payment pay (M.price free act) q) ↔
        worst pay (M.price free act) = value pay) ∧
      (worst pay (M.price free act) = value pay ↔
        ∀ b, value pay ≤ column pay (M.price free act) b) := by
  dsimp only
  have hp := MarkedMass.accepted_price_normalized _ free act positive
  refine ⟨?_,hp,?_,maximizer_iff pay _ hp⟩
  · simp only [invariant]
  · rw [protects_iff]
    exact ⟨fun h ↦ le_antisymm (worst_le_value pay _ hp) h,fun h ↦ h.ge⟩

end
end MindFormal.Security
