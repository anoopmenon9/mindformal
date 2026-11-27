import MindFormal.Example.A595Continuing.World
import Mathlib.Tactic
set_option linter.style.header false

/-! ST7's strict quantitative response, allowing arbitrary simultaneous
changes of other members' bits. -/
namespace MindFormal.A617Settling
noncomputable section
open Set RetainedClock
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A]

def crossInput (m : A → Bool) (a : A) : ℝ :=
  (∑ b ∈ Finset.univ.erase a, A595Continuing.bitValue (m b)) /
    (2 * (max 1 (Fintype.card A - 1) : ℕ))

theorem crossInput_bounds (m : A → Bool) (a : A) :
    crossInput m a ∈ Icc (0 : ℝ) (1 / 2) := by
  have hd : (0 : ℝ) < (max 1 (Fintype.card A - 1) : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) (le_max_left _ _))
  have hs0 : 0 ≤ ∑ b ∈ Finset.univ.erase a, A595Continuing.bitValue (m b) :=
    Finset.sum_nonneg fun b _ ↦ (A595Continuing.bitValue_bounds (m b)).1
  have hs : (∑ b ∈ Finset.univ.erase a, A595Continuing.bitValue (m b)) ≤
      (max 1 (Fintype.card A - 1) : ℕ) := by
    calc
      _ ≤ ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) :=
        Finset.sum_le_sum fun b _ ↦ (A595Continuing.bitValue_bounds (m b)).2
      _ = (Fintype.card A - 1 : ℕ) := by simp
      _ ≤ (max 1 (Fintype.card A - 1) : ℕ) := by exact_mod_cast le_max_right 1 _
  refine ⟨div_nonneg hs0 (by positivity), ?_⟩
  apply (div_le_iff₀ (by positivity : (0 : ℝ) <
    2 * (max 1 (Fintype.card A - 1) : ℕ))).mpr
  nlinarith

theorem received_decomposition (m : A → Bool) (a : A) :
    A595Continuing.received m a = 1 + A595Continuing.bitValue (m a) + crossInput m a := rfl

/-- Every change of a receiver's own bit changes its received ST7 input
by at least one half, regardless of simultaneous changes of every other
bit. Thus cancellation by simultaneous acts is impossible, also for one mind. -/
theorem own_bit_input_separation (m m' : A → Bool) (a : A) (ha : m a ≠ m' a) :
    (1 / 2 : ℝ) ≤ |A595Continuing.received m a - A595Continuing.received m' a| := by
  rw [received_decomposition, received_decomposition]
  have h0 := crossInput_bounds m a
  have h1 := crossInput_bounds m' a
  rcases h0 with ⟨h00, h01⟩
  rcases h1 with ⟨h10, h11⟩
  cases hm : m a <;> cases hm' : m' a
  · exact False.elim (ha (hm.trans hm'.symm))
  · simp only [A595Continuing.bitValue, Bool.false_eq_true, ↓reduceIte]
    calc
      (1 / 2 : ℝ) ≤ -(1 + 0 + crossInput m a - (1 + 1 + crossInput m' a)) := by
        linarith only [h01, h10]
      _ ≤ _ := neg_le_abs _
  · simp only [A595Continuing.bitValue, Bool.false_eq_true, ↓reduceIte]
    calc
      (1 / 2 : ℝ) ≤ 1 + 1 + crossInput m a - (1 + 0 + crossInput m' a) := by
        linarith only [h00, h11]
      _ ≤ _ := le_abs_self _
  · exact False.elim (ha (hm.trans hm'.symm))

/-- The installed world's actual memory update has the quantitative
response whenever the receiver's new V prefix contains an odd number of
acts. Other members' prefixes are unrestricted, so coincident acts are kept. -/
theorem advance_input_separation (m : A → Bool)
    (h : A → FiniteActionHistory (Fin 1)) (a : A)
    (ha : nextIndex (h a) % 2 = 1) :
    (1 / 2 : ℝ) ≤ |A595Continuing.received (A595Continuing.advanceBits m h) a -
      A595Continuing.received m a| := by
  apply own_bit_input_separation
  simp only [A595Continuing.advanceBits, ha, decide_true, Bool.xor_true]
  cases m a <;> decide

end
end MindFormal.A617Settling
