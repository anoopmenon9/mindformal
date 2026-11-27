import Mathlib
set_option linter.style.header false

/-! L30a, item 2: the delivery formula required by PG1.14a contradicts the
order's pointwise requirement to deliver both elements at every delivering input.
This file records that primitive-data obstruction; it constructs no bank or run.
-/
namespace MindFormal.PageDelivery
noncomputable section

/-- PG1.14a's exact linear delivery, with A, B, C indexed by 0, 1, 2:
the two elements receive u_A + u_C and u_B + u_C respectively. -/
def delivery : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := fun u d ↦ u d.castSucc + u 2
  map_add' := by
    intro u v
    funext d
    change (u d.castSucc + v d.castSucc) + (u 2 + v 2) =
      (u d.castSucc + u 2) + (v d.castSucc + v 2)
    ring
  map_smul' := by
    intro c u
    funext d
    change c * u d.castSucc + c * u 2 = c * (u d.castSucc + u 2)
    ring

/-- The prescribed delivery is nonnegative on every nonnegative input,
so it satisfies the order's nonnegative linear delivery specification. -/
theorem delivery_nonnegative (u : Fin 3 → ℝ) (hu : 0 ≤ u) : 0 ≤ delivery u :=
  fun d ↦ add_nonneg (hu d.castSucc) (hu 2)

/-- At the nonnegative A-only input, A is a delivering channel: its first
element is exactly one, while its second is exactly zero. No parameters or
run hypotheses enter this evaluation. -/
theorem delivery_at_A :
    0 ≤ (Pi.single (0 : Fin 3) 1 : Fin 3 → ℝ) ∧
      delivery (Pi.single 0 1) 0 = 1 ∧ delivery (Pi.single 0 1) 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Pi.single_apply]
  · norm_num [delivery, Pi.single_apply]
  · norm_num [delivery, Pi.single_apply]

/-- L30a item 2's remaining pointwise obligation is false for its own
PG1.14a shape. A delivering channel means one whose unit input delivers
strictly positively to at least one element. Even with such a channel
strictly positive and all inputs nonnegative, both outputs need not be
strictly positive. The witness is the exact A-only evaluation above. -/
theorem not_pointwise_both :
    ¬ (∀ u : Fin 3 → ℝ, 0 ≤ u →
      (∃ i, 0 < u i ∧ ∃ d, 0 < delivery (Pi.single i 1) d) →
      ∀ d, 0 < delivery u d) := by
  intro hall
  have h := hall (Pi.single 0 1) delivery_at_A.1
    ⟨0, by norm_num [Pi.single_apply], 0, by rw [delivery_at_A.2.1]; norm_num⟩ 1
  rw [delivery_at_A.2.2] at h
  exact (lt_irrefl (0 : ℝ)) h

/-- PG1.14a's received header, with a positive C input and zero operands. -/
def header : Fin 3 → ℝ := ![0, 0, 600]

/-- The gate's received inputs, for any positive scale and either Boolean operand. -/
def gateInput (U : ℝ) (b₁ b₂ : Bool) : Fin 3 → ℝ :=
  ![if b₁ then 10 * U else 0, if b₂ then 10 * U else 0, U]

/-- L30a-r's corrected header obligation: both deliveries are exactly 600. -/
theorem header_delivery : delivery header = fun _ ↦ 600 := by
  ext d
  fin_cases d <;> norm_num [delivery, header]

/-- L30a-r's corrected gate obligation: every scale and all four operand patterns
deliver both elements positively, including the 00 pattern. -/
theorem gate_delivery_positive {U : ℝ} (hU : 0 < U) (b₁ b₂ : Bool) :
    0 ≤ gateInput U b₁ b₂ ∧ ∀ d, 0 < delivery (gateInput U b₁ b₂) d := by
  constructor
  · intro i
    fin_cases i
    · change 0 ≤ if b₁ then 10 * U else 0
      split_ifs <;> positivity
    · change 0 ≤ if b₂ then 10 * U else 0
      split_ifs <;> positivity
    · exact hU.le
  · intro d
    fin_cases d
    · change 0 < (if b₁ then 10 * U else 0) + U
      split_ifs <;> linarith
    · change 0 < (if b₂ then 10 * U else 0) + U
      split_ifs <;> linarith

/-- PG1.6's linear delivery sends the input sum to the first element and twice
the sum to the second, for any finite number of sensed primary contents. -/
def roleDelivery {N : ℕ} : (Fin N → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := fun u d ↦ (d.val + 1 : ℝ) * ∑ i, u i
  map_add' := by
    intro u v
    ext d
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' := by
    intro c u
    ext d
    simp [Finset.mul_sum, mul_left_comm]

/-- PG1.6's delivery preserves the nonnegative input cone in both elements. -/
theorem roleDelivery_nonnegative {N : ℕ} (u : Fin N → ℝ) (hu : 0 ≤ u) :
    0 ≤ roleDelivery u := by
  intro d
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hu i)

/-- Every nonzero nonnegative input gives strictly positive delivery in both
elements; this is uniform over all displays and every finite content set. -/
theorem roleDelivery_positive {N : ℕ} (u : Fin N → ℝ) (hu : 0 ≤ u) (hne : u ≠ 0) :
    ∀ d, 0 < roleDelivery u d := by
  have hi : ∃ i, 0 < u i := by
    by_contra hn
    push Not at hn
    exact hne (funext fun i ↦ le_antisymm (hn i) (hu i))
  obtain ⟨i, hi⟩ := hi
  have hs : 0 < ∑ j, u j := hi.trans_le
    (Finset.single_le_sum (fun j _ ↦ hu j) (Finset.mem_univ i))
  intro d
  exact mul_pos (by positivity) hs

end
end MindFormal.PageDelivery
