import MindFormal.Tools.SecurityGrid.Finite
import MindFormal.Tools.QuantalIdentification
set_option linter.style.header false

namespace MindFormal.A695LogicPaper.Security
noncomputable section
open Set MeasureTheory MindFormal.Security
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B]
  [Nonempty B] [LinearOrder B]

/-- A fixed priority resolves ties between minimizing columns. -/
def minimizingColumn (pay : A → B → ℝ) (p : A → ℝ) : B :=
  Quantal.winner (fun b ↦ -column pay p b)

theorem minimizingColumn_eq (pay : A → B → ℝ) (p : A → ℝ) :
    column pay p (minimizingColumn pay p) = worst pay p := by
  apply le_antisymm
  · apply (le_worst_iff _ _ _).mpr
    intro b
    have h := Quantal.winner_max (fun b ↦ -column pay p b) b
    change -column pay p b ≤ -column pay p (minimizingColumn pay p) at h
    linarith
  · exact worst_le pay p _

/-- The finite, tie-broken minimizing column is measurable on arbitrary
information spaces; neither a finite information partition nor a bound
on reasoning depth is assumed. -/
theorem minimizingColumn_measurable [MeasurableSpace B]
    (pay : A → B → ℝ) (p : Ω → A → ℝ)
    (hp : ∀ a, Measurable (fun ω ↦ p ω a)) :
    Measurable (fun ω ↦ minimizingColumn pay (p ω)) := by
  have hv : Measurable (fun ω b ↦ -column pay (p ω) b) :=
    Measurable.of_eval fun b ↦ (Finset.measurable_sum _
      fun a _ ↦ (hp a).mul_const (pay a b)).neg
  have h := (Quantal.winner_measurable (A := B) (fun _ ↦ 0)).comp hv
  simpa [Function.comp_def,minimizingColumn] using h

/-- SD27: conditional security uniformly over measurable simultaneous
opponent response kernels with the same focal conditional mixture is
equivalent to the worst-column inequality almost everywhere. `payment`
is the product conditional expectation, so the stated private-choice
conditional independence is exactly the convention under which it is
the actual conditional payment. The converse constructs a measurable
minimizing pure response, including all priority ties. -/
theorem conditional_iff [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure Ω) (pay : A → B → ℝ)
    (p : Ω → {p : A → ℝ // FiniteDecision.Probability p})
    (hp : ∀ a, Measurable (fun ω ↦ (p ω).val a)) (threshold : ℝ) :
    (∀ q : Ω → {q : B → ℝ // FiniteDecision.Probability q},
      (∀ b, Measurable (fun ω ↦ (q ω).val b)) →
      ∀ᵐ ω ∂μ, threshold ≤ payment pay (p ω).val (q ω).val) ↔
      ∀ᵐ ω ∂μ, threshold ≤ worst pay (p ω).val := by
  constructor
  · intro h
    let pick : Ω → B := fun ω ↦ minimizingColumn pay (p ω).val
    have hm : Measurable pick := minimizingColumn_measurable pay (fun ω ↦ (p ω).val) hp
    let q : Ω → {q : B → ℝ // FiniteDecision.Probability q} := fun ω ↦
      ⟨fun b ↦ if b = pick ω then 1 else 0,
        ⟨fun b ↦ by dsimp; split_ifs <;> norm_num,by simp⟩⟩
    have hq (b : B) : Measurable (fun ω ↦ (q ω).val b) := by
      exact Measurable.ite (measurableSet_eq_fun measurable_const hm)
        measurable_const measurable_const
    filter_upwards [h q hq] with ω hω
    have he : payment pay (p ω).val (q ω).val = worst pay (p ω).val := by
      simpa [payment,q,pick] using minimizingColumn_eq pay (p ω).val
    rwa [he] at hω
  · intro h q _
    filter_upwards [h] with ω hω
    exact (protects_iff pay (p ω).val threshold).mpr hω (q ω).val (q ω).property

/-- SD27 with its own security threshold, retaining the same actual
focal conditional mixture as opponent response kernels vary. -/
theorem information_test [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure Ω) (pay : A → B → ℝ)
    (p : Ω → {p : A → ℝ // FiniteDecision.Probability p})
    (hp : ∀ a, Measurable (fun ω ↦ (p ω).val a)) (ε : ℝ) :
    (∀ q : Ω → {q : B → ℝ // FiniteDecision.Probability q},
      (∀ b, Measurable (fun ω ↦ (q ω).val b)) →
      ∀ᵐ ω ∂μ, value pay - ε ≤ payment pay (p ω).val (q ω).val) ↔
      ∀ᵐ ω ∂μ, value pay - ε ≤ worst pay (p ω).val :=
  conditional_iff μ pay p hp (value pay - ε)

omit [Nonempty B] [LinearOrder B] in
/-- Conditional independence identifies the actual joint payoff with
the product conditional expectation used in SD27. This is an exact
finite identity; independence is a named source premise, never inferred
from unconditional marginal frequencies. -/
theorem independent_payment (pay : A → B → ℝ)
    (p : A → ℝ) (q : B → ℝ) (joint : A → B → ℝ)
    (independent : ∀ a b, joint a b = p a * q b) :
    (∑ a, ∑ b, joint a b*pay a b) = payment pay p q := by
  simp_rw [independent,mul_assoc]
  rw [Finset.sum_comm]
  simp only [payment,column,Finset.mul_sum]
  congr 1
  funext b
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [LinearOrder B] in
/-- SD27 on actual joint conditional payments, not merely on a product
formula. For each measurable opponent response the joint conditional
masses satisfy exactly the source private-choice independence premise.
The necessity test constructs the product joint masses itself. -/
theorem actual_information_test [Nonempty A]
    (μ : Measure Ω) (pay : A → B → ℝ)
    (p : Ω → {p : A → ℝ // FiniteDecision.Probability p})
    (hp : ∀ a, Measurable (fun ω ↦ (p ω).val a)) (ε : ℝ) :
    (∀ q : Ω → {q : B → ℝ // FiniteDecision.Probability q},
      (∀ b, Measurable (fun ω ↦ (q ω).val b)) →
      ∀ joint : Ω → A → B → ℝ,
        (∀ᵐ ω ∂μ, ∀ a b, joint ω a b = (p ω).val a * (q ω).val b) →
        ∀ᵐ ω ∂μ, value pay - ε ≤ ∑ a, ∑ b, joint ω a b * pay a b) ↔
      ∀ᵐ ω ∂μ, value pay - ε ≤ worst pay (p ω).val := by
  let : LinearOrder B :=
    LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  let : MeasurableSpace B := ⊤
  have : MeasurableSingletonClass B := ⟨fun _ ↦ trivial⟩
  constructor
  · intro h
    apply (information_test μ pay p hp ε).mp
    intro q hq
    have hh := h q hq (fun ω a b ↦ (p ω).val a * (q ω).val b)
      (Filter.Eventually.of_forall fun _ _ _ ↦ rfl)
    filter_upwards [hh] with ω hω
    rwa [independent_payment pay (p ω).val (q ω).val
      (fun a b ↦ (p ω).val a * (q ω).val b) (fun _ _ ↦ rfl)] at hω
  · intro h q hq joint hi
    have hh := (information_test μ pay p hp ε).mpr h q hq
    filter_upwards [hh,hi] with ω hω independent
    rw [independent_payment pay (p ω).val (q ω).val (joint ω) independent]
    exact hω

end
end MindFormal.A695LogicPaper.Security
