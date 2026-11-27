import MindFormal.Tools.AfriatEnvelope
set_option linter.style.header false

namespace MindFormal.MarketWelfare
noncomputable section
open Set
open scoped BigOperators
variable {P C : Type*} [Fintype P] [Fintype C]

/-- Common physical expenditure, without identifying different people's units. -/
def spending (price bundle : C → ℝ) : ℝ := ∑ c, price c * bundle c

/-- Relative local nonsatiation for a transitive judging relation on its
whole declared bundle domain. No utility representation is required. -/
def RelationNonsatiated (domain : Set (C → ℝ)) (pref : (C → ℝ) → (C → ℝ) → Prop) : Prop :=
  ∀ y ∈ domain, ∀ V, IsOpen V → y ∈ V →
    ∃ z ∈ V, z ∈ domain ∧ pref z y ∧ ¬pref y z

/-- A weak improvement cannot have budget slack: local nonsatiation inside
the open budget would give an affordable strict improvement. -/
theorem weak_improvement_cost (domain : Set (C → ℝ))
    (pref : (C → ℝ) → (C → ℝ) → Prop)
    (trans : ∀ ⦃x y z⦄, pref x y → pref y z → pref x z) (nonsatiated : RelationNonsatiated domain
      pref)
    (price holding : C → ℝ) (wealth : ℝ)
    (best : ∀ y ∈ domain, spending price y ≤ wealth → pref holding y)
    (y : C → ℝ) (hy : y ∈ domain) (improved : pref y holding) :
    wealth ≤ spending price y := by
  by_contra hn
  have hv : IsOpen {x : C → ℝ | spending price x < wealth} := by
    apply isOpen_lt _ continuous_const
    unfold spending
    fun_prop
  obtain ⟨z, hz, hzD, _, hnz⟩ := nonsatiated y hy _ hv (lt_of_not_ge hn)
  exact hnz (trans improved (best z hzD hz.le))

/-- Same - date endpoint efficiency, on complete domains and any finite
population, by summing the strict resource - price contradiction. -/
theorem endpoint_efficiency (domain : P → Set (C → ℝ))
    (pref : P → (C → ℝ) → (C → ℝ) → Prop)
    (trans : ∀ l, ∀ ⦃x y z⦄, pref l x y → pref l y z → pref l x z)
    (nonsatiated : ∀ l, RelationNonsatiated (domain l) (pref l))
    (price : C → ℝ) (nonnegative : ∀ c, 0 ≤ price c)
    (holding endowment : P → C → ℝ)
    (best : ∀ l y, y ∈ domain l → spending price y ≤ spending price (endowment l) →
      pref l (holding l) y) :
    ¬∃ y : P → C → ℝ, (∀ l, y l ∈ domain l) ∧
      (∀ c, (∑ l, y l c) ≤ ∑ l, endowment l c) ∧
      (∀ l, pref l (y l) (holding l)) ∧
      ∃ l, ¬pref l (holding l) (y l) := by
  rintro ⟨y, hy, feasible, weak, l, strict⟩
  have hweak (k : P) : spending price (endowment k) ≤ spending price (y k) :=
    weak_improvement_cost (domain k) (pref k) (trans k) (nonsatiated k)
      price (holding k) (spending price (endowment k)) (best k) (y k) (hy k) (weak k)
  have hstrict : spending price (endowment l) < spending price (y l) := by
    by_contra hn
    exact strict (best l (y l) (hy l) (le_of_not_gt hn))
  have hs : (∑ k, spending price (endowment k)) < ∑ k, spending price (y k) :=
    Finset.sum_lt_sum (fun k _ ↦ hweak k) ⟨l, Finset.mem_univ l, hstrict⟩
  have hresource : (∑ k, spending price (y k)) ≤ ∑ k, spending price (endowment k) := by
    unfold spending
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset P))]
    apply Finset.sum_le_sum
    intro c _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (feasible c) (nonnegative c)
  exact (not_lt_of_ge hresource) hs

/-- Implementation - dependent transfers: their own prices finance exactly
the targets, and endpoint support must be checked on the produced profile. -/
theorem redistribution_finance (price : C → ℝ) (target endowment : P → C → ℝ)
    (resources : ∀ c, (∑ l, target l c) = ∑ l, endowment l c)
    (domain : P → Set (C → ℝ))
    (produced : P → (C → ℝ) → (C → ℝ) → Prop) :
    let transfer := fun l ↦ spending price (fun c ↦ target l c - endowment l c)
    (∑ l, transfer l) = 0 ∧
    (∀ l, spending price (endowment l) + transfer l = spending price (target l)) ∧
    ((∀ l y, y ∈ domain l → spending price y ≤ spending price (endowment l) + transfer l →
      produced l (target l) y) ↔
    (∀ l y, y ∈ domain l → spending price y ≤ spending price (target l) →
      produced l (target l) y)) := by
  intro transfer
  have hfund (l : P) : spending price (endowment l) + transfer l = spending price (target l) := by
    dsimp [spending, transfer]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  refine ⟨?_, hfund, ?_⟩
  · dsimp [transfer, spending]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro c _
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, resources, sub_self]
  · simp only [hfund]

end
end MindFormal.MarketWelfare
