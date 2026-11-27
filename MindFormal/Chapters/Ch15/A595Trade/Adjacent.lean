import MindTag
import MindFormal.Tools.A595Trade.Adjacent
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
/-- 18.32.6, L596. P: finite ranked unit-capacity holdings, K≤N.
H: executable transfers between adjacent ranks; in a native application the
funding, quote and assent recurrence conditions are those of the fixed
support theorem. C: an adjacent upward route exists from every allocation
and has exactly its rank deficit L0 transfers, so complete meetings are
unnecessary. Conversely the explicit connected three-trader star at the
lowest rank leaves the middle initial holder at a nonterminal sink: no
permitted upward owner-to-nonowner edge exists. Connected meetings alone
therefore do not certify executable support or repair a spent cash budget. -/
@[clause "18.32" 6]
theorem result_18_32_6_L596 :
    (∀ {N K : ℕ}, K ≤ N → ∀ h : Finset ℕ, h.card = K → h ⊆ Finset.range N →
      ∃ xs, AdjacentRoute N K h xs ∧ xs.length = deficit N K h) ∧
    (∀ i j : Fin 3, ∃ k : Fin 3,
      (i = k ∨ connectedMeetings i k) ∧ (k = j ∨ connectedMeetings k j)) ∧
    (({1} : Finset ℕ) ≠ top 3 1 ∧
      ¬ ∃ s b : Fin 3, s.val ∈ ({1} : Finset ℕ) ∧ b.val ∉ ({1} : Finset ℕ) ∧
        s < b ∧ connectedMeetings s b) :=
  ⟨fun hK h hc hr ↦ adjacent_route hK h hc hr, connected_meetings, connected_nonterminal_sink⟩
end MindFormal.A595Trade
