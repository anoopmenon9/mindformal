import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
set_option linter.style.header false

/-! The finite resource-price contradiction and its full-budget topological premise. -/

namespace MindFormal.MarketComparisonMath
noncomputable section
open Set Filter
open scoped Topology BigOperators

/-- One declared complete transitive order, fixed for the whole evaluation. -/
structure JudgingOrder (X : Type*) where
  weak : X → X → Prop
  complete : ∀ x y, weak x y ∨ weak y x
  transitive : ∀ {x y z}, weak x y → weak y z → weak x z

def JudgingOrder.strict {X : Type*} (R : JudgingOrder X) (x y : X) : Prop :=
  R.weak x y ∧ ¬ R.weak y x

def FullBudgetMaximum {X : Type*} (R : JudgingOrder X) (D : Set X)
    (cost : X → ℝ) (wealth : ℝ) (x : X) : Prop :=
  x ∈ D ∧ cost x ≤ wealth ∧ ∀ y ∈ D, cost y ≤ wealth → R.weak x y

/-- Nonsatiation is relative to the entire declared domain and its neighborhoods. -/
def LocallyNonsatiated {X : Type*} [TopologicalSpace X] (R : JudgingOrder X)
    (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ U ∈ 𝓝[D] x, ∃ y ∈ D, y ∈ U ∧ R.strict y x

/-- Slack leaves a relative neighborhood affordable. Nonsatiation there and
transitivity of this same order prove the weak certificate; maximization proves the strict one. -/
theorem full_budget_certificate {X : Type*} [TopologicalSpace X]
    (R : JudgingOrder X) (D : Set X) (cost : X → ℝ) (wealth : ℝ) (x : X)
    (hmax : FullBudgetMaximum R D cost wealth x)
    (hns : LocallyNonsatiated R D) (hcost : ContinuousOn cost D) :
    (∀ y ∈ D, R.weak y x → wealth ≤ cost y) ∧
    (∀ y ∈ D, R.strict y x → wealth < cost y) := by
  constructor
  · intro y hy hweak
    by_contra h
    have hslack : cost y < wealth := lt_of_not_ge h
    have hnear : {z | cost z < wealth} ∈ 𝓝[D] y :=
      (hcost y hy).eventually (isOpen_Iio.mem_nhds hslack)
    obtain ⟨z,hz,hzbudget,hbetter⟩ := hns y hy _ hnear
    exact hbetter.2 (R.transitive hweak (hmax.2.2 z hz hzbudget.le))
  · intro y hy hstrict
    by_contra h
    exact hstrict.2 (hmax.2.2 y hy (le_of_not_gt h))

variable {Trader Good : Type*} [Fintype Trader] [Fintype Good]

structure ResourcePrices (Good : Type*) where
  quote : Good → ℝ
  nonnegative : ∀ g, 0 ≤ quote g
  nonzero : ∃ g, quote g ≠ 0

def resourceCost (p : ResourcePrices Good) (z : Good → ℝ) : ℝ :=
  ∑ g, p.quote g * z g

/-- All accounted resources and their entire declared bundle domains. -/
structure ResourceAllocation (D : Trader → Set (Good → ℝ))
    (endowment : Trader → Good → ℝ) where
  bundle : Trader → Good → ℝ
  domain : ∀ l, bundle l ∈ D l
  feasible : ∀ g, ∑ l, bundle l g ≤ ∑ l, endowment l g

def PriceCertificate (D : Trader → Set (Good → ℝ))
    (endowment : Trader → Good → ℝ) (p : ResourcePrices Good)
    (R : Trader → JudgingOrder (Good → ℝ)) (candidate : ResourceAllocation D endowment) : Prop :=
  (∀ l z, z ∈ D l → (R l).weak z (candidate.bundle l) →
    resourceCost p (endowment l) ≤ resourceCost p z) ∧
  (∀ l z, z ∈ D l → (R l).strict z (candidate.bundle l) →
    resourceCost p (endowment l) < resourceCost p z)

def ParetoImprovement (D : Trader → Set (Good → ℝ)) (endowment : Trader → Good → ℝ)
    (R : Trader → JudgingOrder (Good → ℝ))
    (candidate alternative : ResourceAllocation D endowment) : Prop :=
  (∀ l, (R l).weak (alternative.bundle l) (candidate.bundle l)) ∧
    ∃ l, (R l).strict (alternative.bundle l) (candidate.bundle l)

theorem feasible_cost_bound (D : Trader → Set (Good → ℝ))
    (endowment : Trader → Good → ℝ) (p : ResourcePrices Good)
    (allocation : ResourceAllocation D endowment) :
    (∑ l, resourceCost p (allocation.bundle l)) ≤ ∑ l, resourceCost p (endowment l) := by
  simp only [resourceCost]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun l g ↦ p.quote g * endowment l g)]
  apply Finset.sum_le_sum
  intro g _
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (allocation.feasible g) (p.nonnegative g)

/-- PM3.1 adds costs of resources; it never adds interpersonal utilities. -/
theorem price_excludes_pareto (D : Trader → Set (Good → ℝ))
    (endowment : Trader → Good → ℝ) (p : ResourcePrices Good)
    (R : Trader → JudgingOrder (Good → ℝ)) (candidate : ResourceAllocation D endowment)
    (hcertificate : PriceCertificate D endowment p R candidate) :
    ¬ ∃ alternative : ResourceAllocation D endowment,
      ParetoImprovement D endowment R candidate alternative := by
  rintro ⟨alternative,hweak,j,hstrict⟩
  have hsum : (∑ l, resourceCost p (endowment l)) <
      ∑ l, resourceCost p (alternative.bundle l) := by
    apply Finset.sum_lt_sum
    · intro l _
      exact hcertificate.1 l _ (alternative.domain l) (hweak l)
    · exact ⟨j,Finset.mem_univ j,hcertificate.2 j _ (alternative.domain j) hstrict⟩
  exact (not_lt_of_ge (feasible_cost_bound D endowment p alternative)) hsum

theorem resourceCost_continuous (p : ResourcePrices Good) : Continuous (resourceCost p) := by
  unfold resourceCost
  fun_prop

/-- Full budget maximization and relative local nonsatiation derive PM3.1
on every bundle in D. No equilibrium-existence or stationary-population premise. -/
theorem textbook_price_certificate (D : Trader → Set (Good → ℝ))
    (endowment : Trader → Good → ℝ) (p : ResourcePrices Good)
    (R : Trader → JudgingOrder (Good → ℝ)) (candidate : ResourceAllocation D endowment)
    (hmax : ∀ l, FullBudgetMaximum (R l) (D l) (resourceCost p)
      (resourceCost p (endowment l)) (candidate.bundle l))
    (hns : ∀ l, LocallyNonsatiated (R l) (D l)) :
    PriceCertificate D endowment p R candidate := by
  have h l := full_budget_certificate (R l) (D l) (resourceCost p)
    (resourceCost p (endowment l)) (candidate.bundle l) (hmax l) (hns l)
    (resourceCost_continuous p).continuousOn
  exact ⟨fun l z hz hr ↦ (h l).1 z hz hr,fun l z hz hr ↦ (h l).2 z hz hr⟩

end
end MindFormal.MarketComparisonMath
