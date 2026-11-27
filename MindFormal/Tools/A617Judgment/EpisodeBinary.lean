import MindFormal.Tools.A617Judgment.EpisodeBalance
import MindFormal.Tools.A617Judgment.EpisodeRelabel
set_option linter.style.header false

/-! The balanced binary physical curriculum, including r=0 and r=1.
The generator's positive outcome exposure follows from the other row. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open scoped BigOperators

def binaryTable (r a b : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : Table (Fin 2) (Fin 2) where
  π := fun _ ↦ 1/2
  P := fun e h ↦ if e=h then r else 1-r
  a := a
  b := b
  π_pos := fun _ ↦ by norm_num
  π_sum := by norm_num [Fin.sum_univ_two]
  P_nonneg := fun e h ↦ by split_ifs <;> linarith
  P_sum := by intro e; fin_cases e <;> simp [Fin.sum_univ_two]
  a_pos := ha
  b_pos := hb
  coverage := by
    intro h
    fin_cases h <;> norm_num [Fin.sum_univ_two] <;> ring_nf <;> norm_num

theorem binaryTable_balanced (r a b : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : (binaryTable r a b hr0 hr1 ha hb).Balanced := by
  refine ⟨fun _ ↦ by simp [binaryTable],?_⟩
  intro h
  fin_cases h <;> simp [Table.marginal,binaryTable,Fin.sum_univ_two] <;> ring

def binaryLabel : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

theorem binary_diagonal (r a b : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (i : Fin 4) :
    -max a b ≤ ((binaryTable r a b hr0 hr1 ha hb).generator.relabel binaryLabel).Q i i := by
  change -max a b ≤ (binaryTable r a b hr0 hr1 ha hb).generator.Q
    (binaryLabel.symm i) (binaryLabel.symm i)
  cases binaryLabel.symm i <;> simp only [Table.generator,Table.Q,ite_true]
  · exact neg_le_neg (le_max_left _ _)
  · exact neg_le_neg (le_max_right _ _)

end
end MindFormal.A617Judgment.Episodes
