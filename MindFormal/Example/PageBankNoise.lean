import MindFormal.Example.PageBankClocks
import MindFormal.Run.RestartedExcursion
set_option linter.style.header false

/-! The bank's twelve-row bill and its positive noise choice, at every 0<p<1. -/
namespace MindFormal.PageFamily
noncomputable section
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Activity and relation coordinates only, for any page-family size. -/
abbrev Billed (N : ℕ) := (Fin N × Fin N) ⊕ Fin N

def billedRow {N : ℕ} : Billed N → Coord N
  | .inl ij => .inl ij
  | .inr i => .inr (.inl i)

theorem billed_row_square {N : ℕ} (s : ℝ) (d : Billed N) :
    loadNormSq (matrix s (billedRow d)) = s ^ 2 := by
  cases d <;> simp [loadNormSq, matrix, billedRow]

theorem billed_row_ne_zero {N : ℕ} {s : ℝ} (hs : 0 < s) (d : Billed N) :
    matrix s (billedRow d) ≠ 0 := by
  intro he
  have hh := congrFun he (billedRow d)
  cases d <;> simp [matrix, billedRow] at hh <;> linarith

/-- The exact selected-row bill. Both value elements remain in the run,
but neither is charged in this event. -/
theorem billed_price {N : ℕ} {s : ℝ} (hs : 0 < s) (h : ℝ≥0) (b : ℝ) :
    (∑ d ∈ Finset.univ.filter (fun d : Billed N ↦ matrix s (billedRow d) ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * loadNormSq (matrix s (billedRow d)) * h)))) =
      2 * (N * N + N) * Real.exp (-(b ^ 2 / (2 * s ^ 2 * h))) := by
  have hf : Finset.univ.filter (fun d : Billed N ↦ matrix s (billedRow d) ≠ 0) =
      Finset.univ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact billed_row_ne_zero hs d
  rw [hf]
  simp only [billed_row_square, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul]
  ring

end
end MindFormal.PageFamily

namespace MindFormal.PageBank
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The billed coordinates are the nine relation and three activity rows.
The six positively loaded value rows are deliberately absent. -/
abbrev Billed := (Fin 3 × Fin 3) ⊕ Fin 3

def billedRow : Billed → PageFamily.Coord 3
  | .inl ij => .inl ij
  | .inr i => .inr (.inl i)

theorem billedRow_eq (d : Billed) : billedRow d = PageFamily.billedRow d := by
  cases d <;> rfl

theorem billed_row_square (s : ℝ) (d : Billed) :
    loadNormSq (PageFamily.matrix s (billedRow d)) = s ^ 2 := by
  rw [billedRow_eq]
  exact PageFamily.billed_row_square s d

theorem billed_row_ne_zero {s : ℝ} (hs : 0 < s) (d : Billed) :
    PageFamily.matrix s (billedRow d) ≠ 0 := by
  rw [billedRow_eq]
  exact PageFamily.billed_row_ne_zero hs d

/-- The selected-row price is exactly 24 exponentials, not a charge for
all eighteen nontrace coordinates. This is arithmetic, not a chance premise. -/
theorem billed_price {s : ℝ} (hs : 0 < s) (h : ℝ≥0) :
    (∑ d ∈ Finset.univ.filter (fun d : Billed ↦ PageFamily.matrix s (billedRow d) ≠ 0),
      2 * Real.exp (-((1 / 1000 : ℝ) ^ 2 /
        (2 * loadNormSq (PageFamily.matrix s (billedRow d)) * h)))) =
      24 * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * s ^ 2 * h))) := by
  simp_rw [billedRow_eq]
  convert PageFamily.billed_price (N := 3) hs h (1 / 1000) using 1; norm_num

/-- The entry's common strictly positive loading. -/
def noiseScale (p : ℝ) : ℝ :=
  (1 / 1000) / Real.sqrt (2 * (1 / 5) * Real.log (24 / p))

theorem noiseScale_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : 0 < noiseScale p := by
  have hq : 1 < 24 / p := (lt_div_iff₀ hp).mpr (by linarith)
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (Real.log_pos hq)))

theorem noiseScale_sq {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    noiseScale p ^ 2 = (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 5) * Real.log (24 / p)) := by
  have hq : 1 < 24 / p := (lt_div_iff₀ hp).mpr (by linarith)
  rw [noiseScale, div_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_pos hq).le)]

/-- Every block has the exact entry price p at the chosen loading. -/
theorem block_bill {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    24 * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * noiseScale p ^ 2 * (1 / 5)))) = p := by
  have hq : 1 < 24 / p := (lt_div_iff₀ hp).mpr (by linarith)
  have hl : Real.log (24 / p) ≠ 0 := (Real.log_pos hq).ne'
  have he : (1 / 1000 : ℝ) ^ 2 / (2 * noiseScale p ^ 2 * (1 / 5)) = Real.log (24 / p) := by
    rw [noiseScale_sq hp hp1]
    field_simp
  rw [he, Real.exp_neg, Real.exp_log (by positivity : 0 < 24 / p)]
  field_simp

/-- The .01 header price is 24(p/24)^20, from the same twelve loaded rows. -/
theorem header_bill {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    24 * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * noiseScale p ^ 2 * (1 / 100)))) =
      24 * (p / 24) ^ 20 := by
  have hq : 1 < 24 / p := (lt_div_iff₀ hp).mpr (by linarith)
  have hl : Real.log (24 / p) ≠ 0 := (Real.log_pos hq).ne'
  have he : -((1 / 1000 : ℝ) ^ 2 / (2 * noiseScale p ^ 2 * (1 / 100))) =
      (20 : ℕ) * (-Real.log (24 / p)) := by
    rw [noiseScale_sq hp hp1]
    field_simp
    ring
  rw [he, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity : 0 < 24 / p)]
  congr 2
  field_simp

/-- The header bill is nonnegative and no larger than the block bill. -/
theorem header_price_le {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ 24 * (p / 24) ^ 20 ∧ 24 * (p / 24) ^ 20 ≤ p := by
  have hpow := pow_le_of_le_one (by positivity : 0 ≤ p / 24)
    (by linarith : p / 24 ≤ 1) (by norm_num : (20 : ℕ) ≠ 0)
  exact ⟨by positivity, by linarith⟩

/-- The retained product bound implies the entry's additive bound. -/
theorem product_error_le {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    1 - (1 - 24 * (p / 24) ^ 20) * (1 - p) ^ n ≤ 24 * (p / 24) ^ 20 + n * p := by
  have h0 := header_price_le hp hp1
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) n
  have hpow0 := pow_nonneg (by linarith : 0 ≤ 1 - p) n
  have hpow1 := pow_le_one₀ (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1) (n := n)
  have hm := mul_le_mul_of_nonneg_left hpow1 h0.1
  rw [show 1 + -p = 1 - p by ring] at hb
  nlinarith

/-- The stated finite-computation choice gives strict error below every ε>0. -/
theorem product_error_lt {p ε : ℝ} (hp : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (n : ℕ)
    (hchoice : p ≤ ε / (2 * (n + 1))) :
    1 - (1 - 24 * (p / 24) ^ 20) * (1 - p) ^ n < ε := by
  have hden : (0 : ℝ) < 2 * (n + 1) := by positivity
  have hb := (le_div_iff₀ hden).mp hchoice
  have hh := (header_price_le hp hp1).2
  have he := product_error_le hp hp1 n
  nlinarith

end
end MindFormal.PageBank
