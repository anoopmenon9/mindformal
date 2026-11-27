import MindFormal.Tools.A617Judgment.EpisodeBalance
set_option linter.style.header false

/-! A fair physical selector reports either E or the fully revealing
feature F=H. The finite episode table consists of P followed by I. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {G : Type*} [Fintype G] [Nonempty G]

def revealingPosterior (P : G → G → ℝ) : G ⊕ G → G → ℝ
  | .inl e,h => P e h
  | .inr j,h => if h=j then 1 else 0

theorem revealing_column_sum (P : G → G → ℝ) (hcols : ∀ h, ∑ e, P e h = 1) (h : G) :
    (∑ e : G ⊕ G, (1/(2*(Fintype.card G : ℝ)))*revealingPosterior P e h)=
      1/(Fintype.card G : ℝ) := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (Fintype.card G))
  simp only [Fintype.sum_sum_type,revealingPosterior]
  rw [← Finset.mul_sum,hcols]
  rw [← Finset.mul_sum]
  have hi : (∑ j : G, if h=j then (1 : ℝ) else 0)=1 := by simp
  rw [hi]
  field_simp [hn]
  ring

def revealingTable (P : G → G → ℝ) (hp : ∀ e h, 0 ≤ P e h)
    (hrows : ∀ e, ∑ h, P e h = 1) (hcols : ∀ h, ∑ e, P e h = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Table (G ⊕ G) G where
  π := fun _ ↦ 1/(2*(Fintype.card G : ℝ))
  P := revealingPosterior P
  a := a
  b := b
  π_pos := fun _ ↦ by positivity
  π_sum := by
    have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (Fintype.card G))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Nat.cast_add,nsmul_eq_mul]
    field_simp
    ring
  P_nonneg := by
    intro e h
    cases e with
    | inl e => exact hp e h
    | inr j => dsimp [revealingPosterior]; split_ifs <;> norm_num
  P_sum := by
    intro e
    cases e with
    | inl e => exact hrows e
    | inr j => simp [revealingPosterior]
  a_pos := ha
  b_pos := hb
  coverage := by
    intro h
    rw [revealing_column_sum P hcols]
    positivity

theorem revealingTable_balanced (P : G → G → ℝ) (hp : ∀ e h, 0 ≤ P e h)
    (hrows : ∀ e, ∑ h, P e h = 1) (hcols : ∀ h, ∑ e, P e h = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (revealingTable P hp hrows hcols a b ha hb).Balanced := by
  refine ⟨?_,?_⟩
  · intro e
    simp only [revealingTable,Fintype.card_sum,Nat.cast_add,two_mul]
  · intro h
    exact revealing_column_sum P hcols h

omit [Nonempty G] in
theorem revealing_joint_posterior (P : G → G → ℝ) (e j i : G) (hp : 0 < P e j) :
    P e i*(if i=j then 1 else 0)/(∑ k, P e k*(if k=j then 1 else 0))=
      (if i=j then 1 else 0 : ℝ) := by
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases hi : i=j
  · subst i
    simp [ne_of_gt hp]
  · simp [hi]

end
end MindFormal.A617Judgment.Episodes
