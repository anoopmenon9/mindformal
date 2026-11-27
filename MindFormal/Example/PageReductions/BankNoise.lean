import MindFormal.Example.PageReductions.BankClocks
import MindFormal.Example.PageBankNoise
set_option linter.style.header false

/-! The original scalar PAGE2 bank bills twelve rows and retains all three
positive scalar-value innovations. Noise-scale/product algebra is imported. -/
namespace MindFormal.PageReductions.Bank
noncomputable section
open Set MeasureTheory ProbabilityTheory
open PageBank (Billed)
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def billedRow : Billed → Flat.Coord 3
  | .inl ij => .inl ij
  | .inr i => .inr (.inl i)

theorem billed_row_square {s : ℝ} (hs : 0 < s) (d : Billed) :
    loadNormSq (Flat.matrix (parameters s hs) (billedRow d)) = s ^ 2 := by
  cases d <;> simp [loadNormSq, Flat.matrix, parameters, billedRow]

theorem billed_row_ne_zero {s : ℝ} (hs : 0 < s) (d : Billed) :
    Flat.matrix (parameters s hs) (billedRow d) ≠ 0 := by
  intro he
  have hh := congrFun he (billedRow d)
  cases d <;> simp [Flat.matrix, parameters, billedRow] at hh <;> linarith

theorem billed_price {s : ℝ} (hs : 0 < s) (h : ℝ≥0) :
    (∑ d ∈ Finset.univ.filter (fun d : Billed ↦ Flat.matrix (parameters s hs) (billedRow d) ≠ 0),
      2 * Real.exp (-((1 / 1000 : ℝ) ^ 2 /
        (2 * loadNormSq (Flat.matrix (parameters s hs) (billedRow d)) * h)))) =
      24 * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * s ^ 2 * h))) := by
  have hf : Finset.univ.filter (fun d : Billed ↦
      Flat.matrix (parameters s hs) (billedRow d) ≠ 0) = Finset.univ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact billed_row_ne_zero hs d
  rw [hf]
  simp only [billed_row_square, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

end
end MindFormal.PageReductions.Bank
