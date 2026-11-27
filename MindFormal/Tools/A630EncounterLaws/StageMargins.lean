import MindFormal.Tools.A630EncounterLaws.GaussianRegret
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory FiniteDecision A640Standards
open scoped BigOperators

/-- The opponent-law error is charged to both payoff alternatives. -/
theorem opponent_gap {O C : Type*} [Fintype O] (p q : O → ℝ)
    (hp : Probability p) (hq : Probability q) (u : C → O → ℝ)
    {U ε : ℝ} (hU : 0 ≤ U) (range : ∀ c o, u c o ∈ Icc 0 U)
    (error : MarkError.tv p q ≤ ε) (a b : C) :
    |(mean p (u a)-mean p (u b))-(mean q (u a)-mean q (u b))| ≤ 2*U*ε := by
  have ha := (MarkError.expectation p q (u a) (hp.2.trans hq.2.symm)
    (range a)).trans (by simpa using mul_le_mul_of_nonneg_left error hU)
  have hb := (MarkError.expectation p q (u b) (hp.2.trans hq.2.symm)
    (range b)).trans (by simpa using mul_le_mul_of_nonneg_left error hU)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]

/-- A finite chain pays actual conditional certificate probabilities at
each actual successful prefix, without imposing independence. Certificate
events imply the stage result; the result itself is not a new premise. -/
theorem stage_chain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (actual good : ℕ → Set Ω) (ε : ℕ → ℝ)
    (hε : ∀ j, 0 ≤ 1-ε j) (certified : ∀ j, good j ⊆ actual j)
    (conditional : ∀ j, (1-ε j)*μ.real (prefixEvent actual j) ≤
      μ.real (prefixEvent actual j ∩ good j)) (d : ℕ) :
    (∏ j ∈ Finset.range d, (1-ε j)) ≤ μ.real (prefixEvent actual d) := by
  induction d with
  | zero => simp [prefixEvent]
  | succ d ih =>
    rw [Finset.prod_range_succ,prefixEvent]
    have hm : μ.real (prefixEvent actual d ∩ good d) ≤
        μ.real (prefixEvent actual d ∩ actual d) :=
      measureReal_mono (inter_subset_inter_right _ (certified d))
    calc
      _ ≤ μ.real (prefixEvent actual d)*(1-ε d) :=
        mul_le_mul_of_nonneg_right ih (hε d)
      _ = (1-ε d)*μ.real (prefixEvent actual d) := mul_comm _ _
      _ ≤ _ := (conditional d).trans hm

end
end MindFormal.A630EncounterLaws
