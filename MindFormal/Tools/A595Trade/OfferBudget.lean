import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- A public enumeration slot: sweep, seller, distinct buyer, grid price. -/
abbrev OfferIndex (N G T : ℕ) := Fin T × ((s : Fin N) × ({b : Fin N // b ≠ s} × Fin G))

theorem offer_index_card (N G T : ℕ) :
    Fintype.card (OfferIndex N G T) = N * (N - 1) * G * T := by
  have hb (s : Fin N) : Fintype.card {b : Fin N // b ≠ s} = N - 1 := by
    simp [Fintype.card_subtype_compl]
  simp only [OfferIndex, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, hb]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem decision_budget {N G T D : ℕ} (slot : Fin D → OfferIndex N G T × Fin 2)
    (hi : Function.Injective slot) : D ≤ 2 * (N * (N - 1) * G * T) := by
  have h := Fintype.card_le_of_injective slot hi
  rw [Fintype.card_fin, Fintype.card_prod, offer_index_card, Fintype.card_fin] at h
  simpa only [mul_comm _ 2] using h

theorem sweep_offer_budget (N K G : ℕ) :
    Fintype.card (OfferIndex N G (K * (N - K))) = N * (N - 1) * G * K * (N - K) := by
  rw [offer_index_card]
  ring

theorem common_offer_budget (N Q : ℕ) :
    Fintype.card (OfferIndex N 1 Q) = N * (N - 1) * Q := by
  simp only [offer_index_card, mul_one]

end
end MindFormal.A595Trade
