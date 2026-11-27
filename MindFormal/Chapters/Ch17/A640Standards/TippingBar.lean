import MindFormal.Chapters.Ch17.A640Standards.Tipping
set_option linter.style.header false

namespace MindFormal.A640Standards.Tipping
noncomputable section

/-- RM1.21: the load at which a positive balanced activity equals the bar. -/
def barLoad (N g W I α : ℝ) : ℝ := (I + N * W * α) * (1 / (g + α) - N)

/-- The upper root at entry, derived from D0 = 0 and the sign of D1. -/
theorem high_at_enter {N g W I : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g)) :
    symRootHigh N I W (enter N g I) g =
      (N * g * W * (1 - N * g) - I) / (g * N ^ 2 * W) := by
  have hz : symD0 N I (enter N g I) g = 0 := by rw [constant_term hg.ne']; ring
  have hD : symD1 N I W (enter N g I) g =
      -(N * g * W * (1 - N * g) - I) / g := by
    unfold symD1 enter
    field_simp
    ring
  have hn : symD1 N I W (enter N g I) g < 0 := by
    rw [hD]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hcue)) hg
  unfold symRootHigh
  rw [hz, mul_zero, sub_zero, Real.sqrt_sq_eq_abs, abs_of_neg hn, hD]
  field_simp
  ring

/-- The displayed bar load solves the original symmetric quadratic. -/
theorem bar_polynomial {N g W I α : ℝ} (hα : g + α ≠ 0) :
    N ^ 2 * W * α ^ 2 + symD1 N I W (barLoad N g W I α) g * α +
      symD0 N I (barLoad N g W I α) g = 0 := by
  unfold symD1 symD0 barLoad
  field_simp
  ring

/-- A bar strictly between the fold and the entry upper root is crossed
strictly after entry and before the fold load. -/
theorem bar_between {N g W I α : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g))
    (hl : fold N g W I < α) (hu : α < symRootHigh N I W (enter N g I) g) :
    enter N g I < barLoad N g W I α ∧ barLoad N g W I α < leave N g W I := by
  have hf := (width hN hg hW hcue).2.2
  have ha : 0 < α := hf.trans hl
  have hd : 0 < g + α := add_pos hg ha
  have hq := (radical hN hg hW hcue).1
  have he : barLoad N g W I α - enter N g I =
      N ^ 2 * W * α * (symRootHigh N I W (enter N g I) g - α) / (g + α) := by
    rw [high_at_enter hN hg hW hcue]
    unfold barLoad enter
    field_simp
    ring
  have hlv : leave N g W I - barLoad N g W I α =
      N ^ 2 * W * (α - fold N g W I) ^ 2 / (g + α) := by
    unfold leave barLoad fold
    field_simp
    linear_combination -hq
  constructor
  · have := div_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hN) hW) ha)
      (sub_pos.mpr hu)) hd
    linarith
  · have := div_pos (mul_pos (mul_pos (sq_pos_of_pos hN) hW)
      (sq_pos_of_pos (sub_pos.mpr hl))) hd
    linarith

/-- The solution at the bar load is the upper root, not the separator. -/
theorem bar_upper_root {N g W I α : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g)) (hl : fold N g W I < α) :
    symRootHigh N I W (barLoad N g W I α) g = α := by
  have hf := (width hN hg hW hcue).2.2
  have ha : 0 < α := hf.trans hl
  have hd : 0 < g + α := add_pos hg ha
  have hq := (radical hN hg hW hcue).1
  have hpoly := bar_polynomial (N := N) (W := W) (I := I) hd.ne'
  have hidentity : (2 * (N ^ 2 * W) * α + symD1 N I W (barLoad N g W I α) g) *
      (g + α) = N ^ 2 * W * ((g + α) ^ 2 - (g + fold N g W I) ^ 2) := by
    unfold symD1 barLoad fold
    field_simp
    linear_combination hq
  have hp : 0 < (g + α) ^ 2 - (g + fold N g W I) ^ 2 := by nlinarith
  have hs : 0 < 2 * (N ^ 2 * W) * α + symD1 N I W (barLoad N g W I α) g := by
    have := mul_pos (mul_pos (sq_pos_of_pos hN) hW) hp
    rw [← hidentity] at this
    exact (mul_pos_iff_of_pos_right hd).mp this
  have hsq : symD1 N I W (barLoad N g W I α) g ^ 2 -
      4 * (N ^ 2 * W) * symD0 N I (barLoad N g W I α) g =
      (2 * (N ^ 2 * W) * α + symD1 N I W (barLoad N g W I α) g) ^ 2 := by
    linear_combination -4 * (N ^ 2 * W) * hpoly
  unfold symRootHigh
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hs]
  field_simp
  ring

/-- At any positive balanced upper-branch activity, solving for its load
gives precisely RM1.21's cutoff. -/
theorem bar_load_iff {N g W I H α : ℝ} (hα : g + α ≠ 0) :
    N ^ 2 * W * α ^ 2 + symD1 N I W H g * α + symD0 N I H g = 0 ↔
      H = barLoad N g W I α := by
  have he : N ^ 2 * W * α ^ 2 + symD1 N I W H g * α + symD0 N I H g =
      (g + α) * (H - barLoad N g W I α) := by
    unfold symD1 symD0 barLoad
    field_simp
    ring
  rw [he, mul_eq_zero, or_iff_right hα, sub_eq_zero]

end
end MindFormal.A640Standards.Tipping
