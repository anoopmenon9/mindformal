import MindFormal.Example.A705SupportPrograms.PageJoin

set_option linter.style.header false
set_option linter.style.longLine false

/-! (PG3.7): one amplitude, chosen before teaching and execution, pays the preparation and the
gate prices of a prescribed finite run within a prescribed tolerance. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section

/-- The join's native bill for `n` gates at amplitude `ς`: the preparation price and `n` gate
prices. -/
def joinBill (ς : ℝ) (n : ℕ) : ℝ :=
  24 * Real.exp (-(bPrep ^ 2 / (2 * ς ^ 2 * (3 / 2)))) +
    n * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5)))))

theorem joinBill_nonneg (ς : ℝ) (n : ℕ) : 0 ≤ joinBill ς n := by
  unfold joinBill; positivity

/-- PG3.7's amplitude: one value for a prescribed number of gates and tolerance. -/
def pg37Amplitude (n : ℕ) (ε : ℝ) : ℝ :=
  min (bPrep / Real.sqrt (3 * Real.log (96 / ε)))
    ((1 / 1000) / Real.sqrt ((2 / 5) * Real.log (96 * max 1 (n : ℝ) / ε)))

theorem exp_bound_of_amp {b c ς X : ℝ} (hc : 0 < c) (hX : 1 < X) (hς : 0 < ς)
    (hle : ς ≤ b / Real.sqrt (c * Real.log X)) :
    Real.exp (-(b ^ 2 / (c * ς ^ 2))) ≤ 1 / X := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have hs : 0 < Real.sqrt (c * Real.log X) := Real.sqrt_pos.mpr (by positivity)
  have h1 : ς * Real.sqrt (c * Real.log X) ≤ b := by rwa [le_div_iff₀ hs] at hle
  have h2 : ς ^ 2 * (c * Real.log X) ≤ b ^ 2 := by
    have := mul_self_le_mul_self (by positivity) h1
    rw [show ς * Real.sqrt (c * Real.log X) * (ς * Real.sqrt (c * Real.log X)) =
      ς ^ 2 * (Real.sqrt (c * Real.log X)) ^ 2 by ring, Real.sq_sqrt (by positivity)] at this
    nlinarith
  have h3 : Real.log X ≤ b ^ 2 / (c * ς ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  calc Real.exp (-(b ^ 2 / (c * ς ^ 2))) ≤ Real.exp (-Real.log X) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / X := by rw [Real.exp_neg, Real.exp_log (by linarith)]; ring

theorem pg37Amplitude_pos (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < pg37Amplitude n ε := by
  have hb : (0 : ℝ) < bPrep := by unfold bPrep; positivity
  have hX1 : 1 < 96 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hm : (1 : ℝ) ≤ max 1 (n : ℝ) := le_max_left _ _
  have hX2 : 1 < 96 * max 1 (n : ℝ) / ε := by rw [lt_div_iff₀ hε0]; nlinarith
  exact lt_min (div_pos hb (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos hX1))))
    (div_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos hX2))))

/-- Below PG3.7's amplitude the preparation price and the `n` gate prices are each at most `ε/4`. -/
theorem bill_le_of_amp (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ς : ℝ} (hς : 0 < ς)
    (hle : ς ≤ pg37Amplitude n ε) :
    24 * Real.exp (-(bPrep ^ 2 / (2 * ς ^ 2 * (3 / 2)))) ≤ ε / 4 ∧
      n * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5))))) ≤ ε / 4 := by
  have hX1 : 1 < 96 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hm : (1 : ℝ) ≤ max 1 (n : ℝ) := le_max_left _ _
  have hX2 : 1 < 96 * max 1 (n : ℝ) / ε := by rw [lt_div_iff₀ hε0]; nlinarith
  have e1 := exp_bound_of_amp (by norm_num : (0 : ℝ) < 3) hX1 hς (hle.trans (min_le_left _ _))
  have e2 := exp_bound_of_amp (by norm_num : (0 : ℝ) < 2 / 5) hX2 hς (hle.trans (min_le_right _ _))
  have r1 : 2 * ς ^ 2 * (3 / 2) = 3 * ς ^ 2 := by ring
  have r2 : 2 * ς ^ 2 * (1 / 5) = 2 / 5 * ς ^ 2 := by ring
  constructor
  · rw [r1]
    calc 24 * Real.exp (-(bPrep ^ 2 / (3 * ς ^ 2))) ≤ 24 * (1 / (96 / ε)) := by gcongr
      _ = ε / 4 := by field_simp; ring
  · rw [r2]
    have h0 : 0 ≤ Real.exp (-((1 / 1000) ^ 2 / (2 / 5 * ς ^ 2))) := (Real.exp_pos _).le
    have hn : (n : ℝ) ≤ max 1 (n : ℝ) := le_max_right _ _
    calc (n : ℝ) * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 / 5 * ς ^ 2))))
        ≤ max 1 (n : ℝ) * (24 * (1 / (96 * max 1 (n : ℝ) / ε))) := by
          apply mul_le_mul hn (by gcongr) (by positivity) (by positivity)
      _ = ε / 4 := by field_simp; ring

theorem joinBill_le (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ς : ℝ} (hς : 0 < ς)
    (hle : ς ≤ pg37Amplitude n ε) : joinBill ς n ≤ ε / 2 := by
  obtain ⟨h1, h2⟩ := bill_le_of_amp n hε0 hε1 hς hle
  unfold joinBill; linarith

end
end MindFormal.A705SupportPrograms.Page
