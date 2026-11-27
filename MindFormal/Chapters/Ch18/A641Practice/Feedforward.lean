import MindFormal.Chapters.Ch18.Feedforward
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set LoadRegions

/-- Breadth uses every vertex of the declared finite nonnegative graph
and its computed self-consistent complete pool. -/
@[clause "23.9" 15]
theorem result_23_9_15_L646 (N : ℕ) {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hs : σ₀ ≤ σ₁) (g α : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) :
    {i : Fin N | α ≤ forward g (fullPool N h₁ g input W hW) input W i} ⊆
      {i : Fin N | α ≤ forward g (fullPool N h₀ g input W hW) input W i} ∧
    (Finset.univ.filter (fun i : Fin N ↦ α ≤ forward g (fullPool N h₁ g input W hW) input W i)).card ≤
      (Finset.univ.filter (fun i : Fin N ↦ α ≤ forward g (fullPool N h₀ g input W hW) input W i)).card := by
  classical
  have hsub : ∀ i : Fin N, α ≤ forward g (fullPool N h₁ g input W hW) input W i →
      α ≤ forward g (fullPool N h₀ g input W hW) input W i :=
    fun i hi ↦ hi.trans (balanced_forward_antitone N h₀ h₁ hs g input W hW i)
  exact ⟨fun i hi ↦ hsub i hi,Finset.card_le_card (by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hsub i hi)⟩

/-- Any declared path has at least the same consecutive supported
prefix after lowering the floor. This orders chain reach as well as
breadth; it imposes no tradeoff between the two. -/
@[clause "23.9" 20]
theorem result_23_9_20_L646 (N : ℕ) {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hs : σ₀ ≤ σ₁) (g α : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) {length : ℕ} (path : Fin length → Fin N) :
    ∀ d : ℕ,
      (∀ j : Fin length, j.val < d → α ≤ forward g (fullPool N h₁ g input W hW) input W (path j)) →
      (∀ j : Fin length, j.val < d → α ≤ forward g (fullPool N h₀ g input W hW) input W (path j)) := by
  intro d h j hj
  exact (h j hj).trans (balanced_forward_antitone N h₀ h₁ hs g input W hW (path j))

end
end MindFormal.A641Practice
