import MindFormal.Chapters.Ch17.PolicyTests
set_option linter.style.header false

namespace MindFormal.PolicyTests
noncomputable section
open scoped BigOperators

/-- A finite external perfect-information comparison tree. Chance and partner
nodes retain their policies. Entering states are included in the histories
represented by the tree, also after a tested contingent deviation. -/
inductive PolicyTree where
  | terminal (payoff : ℝ)
  | move (n : ℕ) (played deviation : Fin (n + 1) → ℝ)
      (controlled : Bool) (γ ε : ℝ) (next : Fin (n + 1) → PolicyTree)

namespace PolicyTree

def native : PolicyTree → ℝ
  | .terminal u => u
  | .move _ p _ _ _ _ next => ∑ a, p a * native (next a)

def deviated : PolicyTree → ℝ
  | .terminal u => u
  | .move _ _ q _ _ _ next => ∑ a, q a * deviated (next a)

def pathBudget : PolicyTree → ℝ
  | .terminal _ => 0
  | .move _ _ _ c γ ε next =>
      (if c then γ + 2 * ε else 0) +
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ pathBudget (next a))

def legal : PolicyTree → Prop
  | .terminal _ => True
  | .move _ p q c _ _ next =>
      FiniteDecision.Probability p ∧ FiniteDecision.Probability q ∧
      (c = false → q = p) ∧ ∀ a, legal (next a)

def localMargins : PolicyTree → Prop
  | .terminal _ => True
  | .move _ p _ c γ ε next =>
      (c = true → ∀ a, native (next a) - ∑ b, p b * native (next b) ≤ γ + 2 * ε) ∧
      ∀ a, localMargins (next a)

/-- Backwards replacement pays the largest sum on a path. It does not pay
the sum over all nodes, or omit nodes unreachable under the played policy. -/
theorem telescoping (tree : PolicyTree) (hl : tree.legal) (hm : tree.localMargins) :
    tree.deviated - tree.native ≤ tree.pathBudget := by
  induction tree with
  | terminal u => simp [native, deviated, pathBudget]
  | move n p q c γ ε next ih =>
    obtain ⟨hp, hq, fixed, hnext⟩ := hl
    obtain ⟨hlocal, margins⟩ := hm
    have hc : (∑ a, q a * native (next a)) - ∑ a, p a * native (next a) ≤
        if c then γ + 2 * ε else 0 := by
      cases c with
      | false => simp [fixed rfl]
      | true =>
        have havg : (∑ a, q a * native (next a)) ≤
            (∑ a, p a * native (next a)) + (γ + 2 * ε) := by
          calc
            _ ≤ ∑ a, q a * ((∑ b, p b * native (next b)) + (γ + 2 * ε)) :=
              Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (by linarith [hlocal rfl a]) (hq.1 a)
            _ = _ := by rw [← Finset.sum_mul, hq.2, one_mul]
        simpa using (sub_le_iff_le_add'.mpr havg)
    have hi : (∑ a, q a * deviated (next a)) - ∑ a, q a * native (next a) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ pathBudget (next a)) := by
      calc
        _ = ∑ a, q a * (deviated (next a) - native (next a)) := by
          simp [mul_sub, Finset.sum_sub_distrib]
        _ ≤ ∑ a, q a * Finset.univ.sup' Finset.univ_nonempty
            (fun a ↦ pathBudget (next a)) := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left
            ((ih a (hnext a) (margins a)).trans
              (Finset.le_sup' (fun b ↦ pathBudget (next b)) (Finset.mem_univ a)))
            (hq.1 a)
        _ = _ := by rw [← Finset.sum_mul, hq.2, one_mul]
    change (∑ a, q a * deviated (next a)) - ∑ a, p a * native (next a) ≤ _
    change _ ≤ (if c then γ + 2 * ε else 0) +
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ pathBudget (next a))
    linarith

end PolicyTree
end
end MindFormal.PolicyTests
