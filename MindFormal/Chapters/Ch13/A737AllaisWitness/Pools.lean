import MindFormal.Chapters.Ch13.A737AllaisWitness.Facts

set_option linter.style.header false

/-! The designed supports by phase, the complete pools and the reference
targets of Equation I computed from them. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set Real A730ValueChoice A730ValueChoice.Coefficients DescriptionWeightsAlgebra

/-- The phase of a time. -/
def phaseOf (t : ℝ) : Fin 7 :=
  if t < dd then 0 else if t < 2 * dd then 1 else if t < 2 * dd + 1 then 2
  else if t < 2 * dd + 11 then 3 else if t < 3 * dd + 11 then 4
  else if t < 4 * dd + 11 then 5 else 6

theorem piece_eq (f : Fin 7 → ℝ → ℝ) (t : ℝ) : piece f t = f (phaseOf t) t := by
  unfold piece phaseOf; split_ifs <;> rfl

theorem zbar_eq (c : Cal) (t : ℝ) (i : Fin 16) :
    zbar c t i = phaseSupport c (phaseOf t) t i := piece_eq _ t

theorem phaseOf_0 {t : ℝ} (h : t < dd) : phaseOf t = 0 := by simp [phaseOf, h]
theorem phaseOf_1 {t : ℝ} (h1 : dd ≤ t) (h2 : t < 2 * dd) : phaseOf t = 1 := by
  simp [phaseOf, not_lt.mpr h1, h2]
theorem phaseOf_2 {t : ℝ} (h1 : 2 * dd ≤ t) (h2 : t < 2 * dd + 1) : phaseOf t = 2 := by
  have := dd_pos
  simp [phaseOf, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr h1, h2]
theorem phaseOf_3 {t : ℝ} (h1 : 2 * dd + 1 ≤ t) (h2 : t < 2 * dd + 11) : phaseOf t = 3 := by
  have := dd_pos
  simp [phaseOf, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr (show 2 * dd ≤ t by linarith),
    not_lt.mpr h1, h2]
theorem phaseOf_4 {t : ℝ} (h1 : 2 * dd + 11 ≤ t) (h2 : t < 3 * dd + 11) : phaseOf t = 4 := by
  have := dd_pos
  simp [phaseOf, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr (show 2 * dd ≤ t by linarith),
    not_lt.mpr (show 2 * dd + 1 ≤ t by linarith), not_lt.mpr h1, h2]
theorem phaseOf_5 {t : ℝ} (h1 : 3 * dd + 11 ≤ t) (h2 : t < 4 * dd + 11) : phaseOf t = 5 := by
  have := dd_pos
  simp [phaseOf, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr (show 2 * dd ≤ t by linarith),
    not_lt.mpr (show 2 * dd + 1 ≤ t by linarith), not_lt.mpr (show 2 * dd + 11 ≤ t by linarith),
    not_lt.mpr h1, h2]
theorem phaseOf_6 {t : ℝ} (h1 : 4 * dd + 11 ≤ t) : phaseOf t = 6 := by
  have := dd_pos
  simp [phaseOf, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr (show 2 * dd ≤ t by linarith),
    not_lt.mpr (show 2 * dd + 1 ≤ t by linarith), not_lt.mpr (show 2 * dd + 11 ≤ t by linarith),
    not_lt.mpr (show 3 * dd + 11 ≤ t by linarith), not_lt.mpr h1]

/-- The phase intervals, read back. -/
theorem phaseOf_spec (t : ℝ) :
    (phaseOf t = 0 → t < dd) ∧ (phaseOf t = 1 → dd ≤ t ∧ t < 2 * dd) ∧
    (phaseOf t = 2 → 2 * dd ≤ t ∧ t < 2 * dd + 1) ∧
    (phaseOf t = 3 → 2 * dd + 1 ≤ t ∧ t < 2 * dd + 11) ∧
    (phaseOf t = 4 → 2 * dd + 11 ≤ t ∧ t < 3 * dd + 11) ∧
    (phaseOf t = 5 → 3 * dd + 11 ≤ t ∧ t < 4 * dd + 11) ∧ (phaseOf t = 6 → 4 * dd + 11 ≤ t) := by
  unfold phaseOf
  split_ifs with h0 h1 h2 h3 h4 h5 <;> simp_all

/-- Every designed support is nonnegative once the retained scores are. -/
theorem phaseSupport_nonneg (c : Cal) (hJ : 0 ≤ c.JA ∧ 0 ≤ c.JB ∧ 0 ≤ c.JC ∧ 0 ≤ c.JD)
    (k : Fin 7) (t : ℝ) (i : Fin 16) : 0 ≤ phaseSupport c k t i := by
  obtain ⟨hA, hB, hC, hD⟩ := hJ
  have e1 := mul_nonneg hA (exp_pos (2 * dd - t)).le
  have e2 := mul_nonneg hB (exp_pos (2 * dd - t)).le
  have e3 := mul_nonneg hC (exp_pos (4 * dd + 11 - t)).le
  have e4 := mul_nonneg hD (exp_pos (4 * dd + 11 - t)).le
  fin_cases k <;> fin_cases i <;> simp [phaseSupport] <;> norm_num <;> linarith

/-- The complete pool of the designed supports, with the floor `1/2`. -/
def zpool (c : Cal) (t : ℝ) : ℝ := pool (1 / 2) (zbar c t)

theorem zpool_phase (c : Cal) (t : ℝ) :
    (phaseOf t = 0 → zpool c t = 10) ∧ (phaseOf t = 1 → zpool c t = 12) ∧
    (phaseOf t = 2 → zpool c t = 3 + (c.JA + c.JB) * exp (-(t - 2 * dd))) ∧
    (phaseOf t = 3 → zpool c t = 1) ∧ (phaseOf t = 4 → zpool c t = 11) ∧
    (phaseOf t = 5 → zpool c t = 11) ∧
    (phaseOf t = 6 → zpool c t = 3 + (c.JC + c.JD) * exp (-(t - (4 * dd + 11)))) := by
  simp only [zpool, pool, zbar_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · rw [h]; simp [phaseSupport, Fin.sum_univ_succ]; ring

end
end MindFormal.A737AllaisWitness
