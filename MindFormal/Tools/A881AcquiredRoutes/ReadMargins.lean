import MindFormal.Tools.A881AcquiredRoutes.FirstRoot
set_option linter.style.header false

/-! Closed first-contact brackets include entry contacts, endpoints and
tangencies. Strict margins transport both successful and failed reads. -/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set

theorem firstContact_by {f : ℝ → ℝ} (hf : Continuous f) {H t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) H) (hft : 0 ≤ f t) :
    ∃ τ ≤ t, firstContact f H = some τ := by
  have hn : (contactSet f H).Nonempty := ⟨t, ht, hft⟩
  refine ⟨sInf (contactSet f H), ?_, by simp [firstContact, hn]⟩
  exact csInf_le
    ((isCompact_Icc.inter_right (isClosed_le continuous_const hf)).bddBelow) ⟨ht, hft⟩

theorem read_first_brackets {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y)
    {H ε α : ℝ} (he : ∀ t ∈ Icc (0 : ℝ) H, |x t - y t| ≤ ε) :
    (∀ τ, firstContact (fun t => x t - α) H = some τ →
      ∃ l ≤ τ, firstContact (fun t => y t - (α - ε)) H = some l) ∧
    (∀ u, firstContact (fun t => y t - (α + ε)) H = some u →
      ∃ τ ≤ u, firstContact (fun t => x t - α) H = some τ) := by
  constructor
  · intro τ hτ
    have hh := (firstContact_some (hx.sub continuous_const)).mp hτ
    apply firstContact_by (hy.sub continuous_const) hh.1
    have hb := (abs_le.mp (he τ hh.1)).2
    have hc : 0 ≤ x τ - α := hh.2.1
    change 0 ≤ y τ - (α - ε)
    linarith
  · intro u hu
    have hh := (firstContact_some (hy.sub continuous_const)).mp hu
    apply firstContact_by (hx.sub continuous_const) hh.1
    have hb := (abs_le.mp (he u hh.1)).1
    have hc : 0 ≤ y u - (α + ε) := hh.2.1
    change 0 ≤ x u - α
    linarith

theorem read_above {x y α ε : ℝ} (he : |x - y| ≤ ε) (hm : α + ε < y) : α < x := by
  have hh := (abs_le.mp he).1
  linarith

theorem read_below {x y α ε : ℝ} (he : |x - y| ≤ ε) (hm : y + ε < α) : x < α := by
  have hh := (abs_le.mp he).2
  linarith

theorem read_winner {x y : ℝ} {x' y' ε : ℝ}
    (he : |x - y| ≤ ε) (he' : |x' - y'| ≤ ε) (hm : y' + 2 * ε < y) : x' < x := by
  have hh := (abs_le.mp he).1
  have hh' := (abs_le.mp he').2
  linarith

end
end MindFormal.A881AcquiredRoutes
