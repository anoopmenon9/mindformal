import MindFormal.Example.A617PaperConsumers.NORWorld
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Billed (N : ℕ) := (Fin N × Fin N) ⊕ Fin N

def billedRow {N : ℕ} : Billed N → Coord N
  | .inl ij => .inl ij
  | .inr i => .inr (.inl i)

def billCount (N : ℕ) : ℝ := 2 * ((N : ℝ) * N + N)

theorem billCount_ge {N : ℕ} (hN : 5 ≤ N) : 60 ≤ billCount N := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  dsimp [billCount]
  nlinarith

theorem billed_row_square {N : ℕ} (hN : 5 ≤ N) (s : ℝ) (d : Billed N) :
    loadNormSq ((constant_noise hN s).matrix (billedRow d)) = s ^ 2 := by
  cases d <;> simp [loadNormSq, constant_noise, loading, billedRow, apply_ite]

theorem billed_row_ne_zero {N : ℕ} (hN : 5 ≤ N) {s : ℝ}
    (hs : 0 < s) (d : Billed N) : (constant_noise hN s).matrix (billedRow d) ≠ 0 := by
  intro he
  have hh := congrFun he (billedRow d)
  cases d <;> simp [constant_noise, loading, billedRow] at hh <;> linarith

theorem billed_price {N : ℕ} (hN : 5 ≤ N) {s : ℝ} (hs : 0 < s) (h : ℝ≥0) :
    (∑ d ∈ Finset.univ.filter (fun d : Billed N ↦
      (constant_noise hN s).matrix (billedRow d) ≠ 0),
      2 * Real.exp (-((1 / 1000 : ℝ) ^ 2 /
        (2 * loadNormSq ((constant_noise hN s).matrix (billedRow d)) * h)))) =
      billCount N * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * s ^ 2 * h))) := by
  have hf : Finset.univ.filter (fun d : Billed N ↦
      (constant_noise hN s).matrix (billedRow d) ≠ 0) = Finset.univ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact billed_row_ne_zero hN hs d
  rw [hf]
  simp only [billed_row_square, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, billCount]
  ring

def noiseScale (N : ℕ) (p : ℝ) : ℝ :=
  (1 / 1000) / Real.sqrt (2 * (1 / 5) * Real.log (billCount N / p))

theorem noiseScale_pos {N : ℕ} (hN : 5 ≤ N) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < noiseScale N p := by
  have hd := billCount_ge hN
  have hq : 1 < billCount N / p := (lt_div_iff₀ hp).mpr (by linarith)
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (Real.log_pos hq)))

theorem noiseScale_sq {N : ℕ} (hN : 5 ≤ N) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    noiseScale N p ^ 2 = (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 5) * Real.log (billCount N / p)) := by
  have hd := billCount_ge hN
  have hq : 1 < billCount N / p := (lt_div_iff₀ hp).mpr (by linarith)
  rw [noiseScale, div_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_pos hq).le)]

theorem block_bill {N : ℕ} (hN : 5 ≤ N) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    billCount N * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * noiseScale N p ^ 2 * (1 / 5)))) = p := by
  have hd := billCount_ge hN
  have hd0 : billCount N ≠ 0 := by linarith
  have hq : 1 < billCount N / p := (lt_div_iff₀ hp).mpr (by linarith)
  have hl : Real.log (billCount N / p) ≠ 0 := (Real.log_pos hq).ne'
  have he : (1 / 1000 : ℝ) ^ 2 / (2 * noiseScale N p ^ 2 * (1 / 5)) = Real.log (billCount N / p)
      := by
    rw [noiseScale_sq hN hp hp1]
    field_simp
  rw [he, Real.exp_neg, Real.exp_log (by positivity : 0 < billCount N / p)]
  field_simp

theorem header_bill {N : ℕ} (hN : 5 ≤ N) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    billCount N * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * noiseScale N p ^ 2 * (1 / 100)))) =
      billCount N * (p / billCount N) ^ 20 := by
  have hd := billCount_ge hN
  have hd0 : billCount N ≠ 0 := by linarith
  have hq : 1 < billCount N / p := (lt_div_iff₀ hp).mpr (by linarith)
  have hl : Real.log (billCount N / p) ≠ 0 := (Real.log_pos hq).ne'
  have he : -((1 / 1000 : ℝ) ^ 2 / (2 * noiseScale N p ^ 2 * (1 / 100))) =
      (20 : ℕ) * (-Real.log (billCount N / p)) := by
    rw [noiseScale_sq hN hp hp1]
    field_simp
    ring
  rw [he, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity : 0 < billCount N / p)]
  congr 2
  field_simp

theorem header_price_le {N : ℕ} (hN : 5 ≤ N) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ billCount N * (p / billCount N) ^ 20 ∧ billCount N * (p / billCount N) ^ 20 ≤ p := by
  have hd := billCount_ge hN
  have hdpos : 0 < billCount N := by linarith
  have hpow := pow_le_of_le_one (by positivity : 0 ≤ p / billCount N)
    ((div_le_one hdpos).mpr (by linarith)) (by norm_num : (20 : ℕ) ≠ 0)
  have hh := mul_le_mul_of_nonneg_left hpow hdpos.le
  rw [mul_div_cancel₀ _ hdpos.ne'] at hh
  exact ⟨by positivity, hh⟩

theorem product_error_lt {N : ℕ} (hN : 5 ≤ N) {p ε : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (n : ℕ)
    (hchoice : p ≤ ε / (2 * (n + 1))) :
    1 - (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ n < ε := by
  have hb := (le_div_iff₀ (show (0 : ℝ) < 2 * (n + 1) by positivity)).mp hchoice
  have hh := header_price_le hN hp hp1
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) n
  have hpow1 := pow_le_one₀ (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1) (n := n)
  have hm := mul_le_mul_of_nonneg_left hpow1 hh.1
  rw [show 1 + -p = 1 - p by ring] at hbern
  nlinarith

end
end MindFormal.A617PaperConsumers.Moving.NOR
