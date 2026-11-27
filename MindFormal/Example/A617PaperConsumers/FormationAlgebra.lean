import MindFormal.Example.A617PaperConsumers.FormationCoefficients

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set
open scoped BigOperators

theorem sum_six (f : Fin 6 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  ring

theorem prediction_upper (W x : Fin 6 → ℝ) {w X : ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ X) (hw : ∀ i, W i ≤ w) (hw0 : 0 ≤ w) :
    ∑ i, W i * x i ≤ 6 * w * X := by
  calc
    _ ≤ ∑ _i : Fin 6, w * X := Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_right (hw i) (hx i).1).trans
        (mul_le_mul_of_nonneg_left (hx i).2 hw0)
    _ = _ := by simp; ring

theorem prediction_abs (W x : Fin 6 → ℝ) {w X : ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ X) (hw : ∀ i, |W i| ≤ w) :
    |∑ i, W i * x i| ≤ 6 * w * X := by
  have hw0 : 0 ≤ w := (abs_nonneg (W 0)).trans (hw 0)
  calc
    _ ≤ ∑ i, |W i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 6, w * X := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (hx i).1]
      exact mul_le_mul (hw i) (hx i).2 (hx i).1 hw0
    _ = _ := by simp; ring

/-- The two active columns are kept separate from the four quiet sources.
No incoming column is deleted from the prediction. -/
theorem prediction_block (W x : Fin 6 → ℝ) {L U K z : ℝ} (hK : 0 ≤ K)
    (hx : ∀ i, 0 ≤ x i) (hout : ∀ i, 2 ≤ i.val → x i ≤ z)
    (hAB : ∀ i, i.val < 2 → L ≤ W i ∧ W i ≤ U)
    (hrest : ∀ i, 2 ≤ i.val → |W i| ≤ K) :
    L * (x 0 + x 1) - 4 * K * z ≤ ∑ i, W i * x i ∧
      ∑ i, W i * x i ≤ U * (x 0 + x 1) + 4 * K * z := by
  have hb i (hi : 2 ≤ i.val) : -K * z ≤ W i * x i ∧ W i * x i ≤ K * z := by
    have hh : |W i * x i| ≤ K * z := by
      rw [abs_mul, abs_of_nonneg (hx i)]
      exact mul_le_mul (hrest i hi) (hout i hi) (hx i) hK
    simpa only [neg_mul] using abs_le.mp hh
  have h0 := hAB 0 (by norm_num)
  have h1 := hAB 1 (by norm_num)
  have h0l := mul_le_mul_of_nonneg_right h0.1 (hx 0)
  have h1l := mul_le_mul_of_nonneg_right h1.1 (hx 1)
  have h0u := mul_le_mul_of_nonneg_right h0.2 (hx 0)
  have h1u := mul_le_mul_of_nonneg_right h1.2 (hx 1)
  have h2 := hb 2 (by norm_num)
  have h3 := hb 3 (by norm_num)
  have h4 := hb 4 (by norm_num)
  have h5 := hb 5 (by norm_num)
  rw [sum_six]
  constructor <;> nlinarith only [h0l, h1l, h0u, h1u, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1,
      h5.2]

/-- An outside row below this raw ceiling is clipped even before the
positive A/B loads have enlarged the full pool. -/
theorem outside_target_zero (J : Fin 6 → ℝ) (hJ : 0 ≤ J) (i : Fin 6)
    (hu : J i ≤ 1 / 10) : normalizedTarget 1 (1 / 10) J i = 0 := by
  have hp : 1 ≤ pool 1 J := by
    unfold pool
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hJ j)
  have hh : normalizedTarget 1 (1 / 10) J i ≤ 0 :=
    (full_target_le J (by norm_num) hJ le_rfl i).mpr (by
      have hm := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 10)
      linarith only [hu, hm])
  exact le_antisymm hh (le_max_right _ _)

/-- A complete unoffered-row III/II bound used below in the actual
continuity induction. All six predictors occur in the signed row norm. -/
theorem quiet_row_drift_bound {ε b V m e p x r w : ℝ}
    (hε : 0 ≤ ε) (hb : 0 ≤ b) (hbε : b ≤ ε / 10 ^ 6) (hb1 : b ≤ 1 / 10 ^ 6)
    (hV : 0 ≤ V) (hm : 0 ≤ m ∧ m ≤ 101 / 10000)
    (he : |e| ≤ 3 * ε) (hp : |p| ≤ 6 * (901 / 1000) * V)
    (hx : 0 ≤ x ∧ x ≤ 2 * b) (hr : 0 ≤ r ∧ r ≤ 901 / 1000) (hw : |w| ≤ V) :
    |m * ((1 / 100) * r * (e - p) + (99 / 100) * x * (r - w))| ≤ ε + (1 / 1000) * V := by
  have hep : |e - p| ≤ 3 * ε + 6 * (901 / 1000) * V :=
    (abs_sub _ _).trans (add_le_add he hp)
  have hrw : |r - w| ≤ 901 / 1000 + V := by
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hr.1]; exact hr.2) hw)
  have hA : |(1 / 100 : ℝ) * r * (e - p)| ≤ (1 / 100) * (901 / 1000) * (3 * ε + 6 * (901 / 1000) *
      V) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by norm_num)) hep
      (abs_nonneg _) (by norm_num)
  have hB : |(99 / 100 : ℝ) * x * (r - w)| ≤ (99 / 100) * (2 * b) * (901 / 1000 + V) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by norm_num)) hrw
      (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_of_nonneg hm.1]
  have hh := (abs_add_le _ _).trans (add_le_add hA hB)
  have htop := mul_le_mul hm.2 hh (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 101 / 10000)
  have hbV := mul_le_mul_of_nonneg_right hb1 hV
  nlinarith only [htop, hbε, hbV, hε, hV]

end
end MindFormal.A617PaperConsumers.Formation
