import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set

def otherPerson (j : Fin 2) : Fin 2 := if j = 0 then 1 else 0
def holding (swapped : Bool) (j : Fin 2) : Fin 2 := if swapped then otherPerson j else j

theorem otherPerson_ne (j : Fin 2) : otherPerson j ≠ j := by
  fin_cases j <;> norm_num [otherPerson]

/-- Every feasible assignment of the two unit goods is one of these two
allocations. The evaluation domain omits no feasible assignment. -/
theorem complete_two_allocations (z : Fin 2 → Fin 2) (hz : Function.Injective z) :
    z = holding false ∨ z = holding true := by
  have hne : z 0 ≠ z 1 := fun he ↦ by
    have h := hz he
    norm_num at h
  have h0 : z 0 = 0 ∨ z 0 = 1 := by omega
  rcases h0 with h0 | h0
  · have h1 : z 1 = 1 := by omega
    left
    funext j
    fin_cases j <;> simp [holding, h0, h1]
  · have h1 : z 1 = 0 := by omega
    right
    funext j
    fin_cases j <;> simp [holding, otherPerson, h0, h1]

/-- A person's own original good is false; the received good is true. -/
def goodJudgment (w : Fin 2 → Bool → ℝ) (j g : Fin 2) : ℝ :=
  if g = j then w j false else w j true

def allocationJudgment (w : Fin 2 → Bool → ℝ) (j : Fin 2) (s : Bool) : ℝ :=
  goodJudgment w j (holding s j)

theorem allocationJudgment_eq (w : Fin 2 → Bool → ℝ) (j : Fin 2) (s : Bool) :
    allocationJudgment w j s = w j s := by
  cases s <;> simp [allocationJudgment, goodJudgment, holding, otherPerson_ne]

def StrictParetoDominates (w : Fin 2 → Bool → ℝ) (better worse : Bool) : Prop :=
  ∀ j, allocationJudgment w j worse < allocationJudgment w j better

/-- The full unit-good budget menu uses the value of the held endowment.
Every affordable good, including the original good, is tested. -/
def SupportsAllocation (w : Fin 2 → Bool → ℝ) (s : Bool) (price : Fin 2 → ℝ) : Prop :=
  ∀ j g, price g ≤ price (holding s j) →
    goodJudgment w j g ≤ allocationJudgment w j s

theorem initial_equal_prices (w : Fin 2 → Bool → ℝ)
    (h : ∀ j, w j false < w j true) : SupportsAllocation w true (fun _ ↦ 1) := by
  intro j g _
  rw [allocationJudgment_eq]
  unfold goodJudgment
  split_ifs
  · exact (h j).le
  · exact le_rfl

theorem endpoint_pareto (w : Fin 2 → Bool → ℝ)
    (h : ∀ j, w j true < w j false) : StrictParetoDominates w false true := by
  intro j
  simpa only [allocationJudgment_eq] using h j

theorem endpoint_no_support (w : Fin 2 → Bool → ℝ)
    (h : ∀ j, w j true < w j false) :
    ¬∃ price : Fin 2 → ℝ, SupportsAllocation w true price := by
  rintro ⟨price, hs⟩
  have h01 : price 1 < price 0 := by
    by_contra hn
    have hb := hs 0 0 (by simpa [holding, otherPerson] using le_of_not_gt hn)
    rw [allocationJudgment_eq] at hb
    simp only [goodJudgment, ite_true] at hb
    exact (not_le_of_gt (h 0)) hb
  have h10 : price 0 < price 1 := by
    by_contra hn
    have hb := hs 1 1 (by simpa [holding, otherPerson] using le_of_not_gt hn)
    rw [allocationJudgment_eq] at hb
    simp only [goodJudgment, ite_true] at hb
    exact (not_le_of_gt (h 1)) hb
  linarith

end
end MindFormal.CompanionExchange
