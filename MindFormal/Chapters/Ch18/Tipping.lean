import MindFormal.Chapters.Ch18.Feedforward
import MindFormal.Chapters.Ch06.SymmetricPhaseLine
set_option linter.style.header false

namespace MindFormal.Tipping
noncomputable section
open Set Filter
open scoped Topology

/-- RM1.20's radical, on the existing symmetric comparison. -/
def Q (N g W I : ℝ) : ℝ := Real.sqrt (W * (N * g * W - I))
def enter (N g I : ℝ) : ℝ := (1 - N * g) * I / g
def leave (N g W I : ℝ) : ℝ := N * (W * (1 + N * g) - I - 2 * Q N g W I)
def otherFold (N g W I : ℝ) : ℝ := N * (W * (1 + N * g) - I + 2 * Q N g W I)
def fold (N g W I : ℝ) : ℝ := Q N g W I / (N * W) - g

/-- The entry's cue interval puts the radical strictly above NgW. -/
theorem radical {N g W I : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g)) :
    (Q N g W I) ^ 2 = W * (N * g * W - I) ∧ N * g * W < Q N g W I := by
  have hc := mul_pos hW (sub_pos.mpr hcue)
  have hp : (N * g * W) ^ 2 < W * (N * g * W - I) := by nlinarith
  have hr : 0 ≤ W * (N * g * W - I) := (sq_nonneg _).trans hp.le
  have hq : (Q N g W I) ^ 2 = W * (N * g * W - I) := Real.sq_sqrt hr
  refine ⟨hq, ?_⟩
  have hq0 : 0 ≤ Q N g W I := Real.sqrt_nonneg _
  have hn : 0 < N * g * W := by positivity
  nlinarith

/-- The two switching loads are separated by the exact strictly positive width. -/
theorem width {N g W I : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g)) :
    leave N g W I - enter N g I = (Q N g W I - N * g * W) ^ 2 / (g * W) ∧
    enter N g I < leave N g W I ∧ 0 < fold N g W I := by
  obtain ⟨hq, hlt⟩ := radical hN hg hW hcue
  have he : leave N g W I - enter N g I =
      (Q N g W I - N * g * W) ^ 2 / (g * W) := by
    unfold leave enter
    field_simp
    nlinarith [hq]
  have hp : 0 < (Q N g W I - N * g * W) ^ 2 / (g * W) :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hlt)) (mul_pos hg hW)
  refine ⟨he, by linarith, ?_⟩
  unfold fold
  rw [sub_pos, lt_div_iff₀ (mul_pos hN hW)]
  nlinarith [hlt]

/-- The constant coefficient vanishes at entry and changes sign there. -/
theorem constant_term {N g I H : ℝ} (hg : g ≠ 0) :
    symD0 N I H g = g * (H - enter N g I) := by
  unfold symD0 enter
  field_simp

/-- The discriminant factors at precisely the two displayed loads. -/
theorem discriminant {N g W I : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g)) (H : ℝ) :
    symD1 N I W H g ^ 2 - 4 * (N ^ 2 * W) * symD0 N I H g =
      (H - leave N g W I) * (H - otherFold N g W I) := by
  have hq := (radical hN hg hW hcue).1
  unfold symD1 symD0 leave otherFold
  linear_combination 4 * N ^ 2 * hq

/-- The discriminant has no other zero. -/
theorem discriminant_zero_iff {N g W I H : ℝ} (hN : 0 < N) (hg : 0 < g)
    (hW : 0 < W) (hcue : I < N * g * W * (1 - N * g)) :
    symD1 N I W H g ^ 2 - 4 * (N ^ 2 * W) * symD0 N I H g = 0 ↔
      H = leave N g W I ∨ H = otherFold N g W I := by
  rw [discriminant hN hg hW hcue, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- At the minus discriminant zero the double root is positive; at the plus
zero it is negative. Both roots here are the project's original roots. -/
theorem fold_roots {N g W I : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g)) :
    symRootLow N I W (leave N g W I) g = fold N g W I ∧
    symRootHigh N I W (leave N g W I) g = fold N g W I ∧
    0 < fold N g W I ∧
    symRootLow N I W (otherFold N g W I) g = -Q N g W I / (N * W) - g ∧
    symRootHigh N I W (otherFold N g W I) g = -Q N g W I / (N * W) - g ∧
    -Q N g W I / (N * W) - g < 0 := by
  have hminus := (discriminant_zero_iff hN hg hW hcue).2 (Or.inl rfl)
  have hplus := (discriminant_zero_iff hN hg hW hcue).2 (Or.inr rfl)
  have ha : -Q N g W I / (N * W) - g < 0 := by
    have : 0 ≤ Q N g W I := Real.sqrt_nonneg _
    have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr this) (mul_pos hN hW).le
    linarith
  refine ⟨?_, ?_, (width hN hg hW hcue).2.2, ?_, ?_, ha⟩ <;>
    simp only [symRootLow, symRootHigh] <;>
    simp only [hminus, hplus, Real.sqrt_zero, sub_zero, add_zero] <;>
    simp only [symD1, leave, otherFold, fold] <;> field_simp <;> ring

/-- Every load strictly inside the width satisfies the existing bistability
hypotheses; none is supplied as a premise. -/
theorem coexistence_holds {N g W I H : ℝ} (hN : 0 < N) (hg : 0 < g)
    (hW : 0 < W) (hI : 0 < I) (hb : 0 < 1 - N * g)
    (hcue : I < N * g * W * (1 - N * g))
    (hH : enter N g I < H) (hHl : H < leave N g W I) :
    0 < H ∧ 0 < symD0 N I H g ∧ symD1 N I W H g < 0 ∧
    4 * (N ^ 2 * W) * symD0 N I H g < symD1 N I W H g ^ 2 := by
  have he : 0 < enter N g I := div_pos (mul_pos hb hI) hg
  have hq := (radical hN hg hW hcue).2
  have hq0 : 0 < Q N g W I := lt_trans (by positivity) hq
  have hl : leave N g W I < otherFold N g W I := by
    unfold leave otherFold
    nlinarith [mul_pos hN hq0]
  have hd := discriminant hN hg hW hcue H
  have hp := mul_pos_of_neg_of_neg (sub_neg.mpr hHl) (sub_neg.mpr (hHl.trans hl))
  refine ⟨he.trans hH, ?_, ?_, by linarith⟩
  · rw [constant_term hg.ne']
    exact mul_pos hg (sub_pos.mpr hH)
  · have hn := mul_pos hN (sub_pos.mpr hq)
    unfold symD1 leave at *
    nlinarith

/-- Inside the switching interval the original phase line has both positive
roots and stable zero, with all signs furnished by sym_roots. -/
theorem coexistence {ν N g W I H : ℝ} (hν : 0 < ν) (hN : 1 ≤ N) (hg : 0 < g)
    (hW : 0 < W) (hI : 0 < I) (hb : 0 < 1 - N * g)
    (hcue : I < N * g * W * (1 - N * g))
    (hH : enter N g I < H) (hHl : H < leave N g W I) :
    0 < symRootLow N I W H g ∧ symRootLow N I W H g < symRootHigh N I W H g ∧
    symDrift ν N I W H g 0 = 0 ∧ symDrift ν N I W H g (symRootLow N I W H g) = 0 ∧
    symDrift ν N I W H g (symRootHigh N I W H g) = 0 ∧
    (∀ y ∈ Ioo 0 (symRootLow N I W H g), symDrift ν N I W H g y < 0) ∧
    (∀ y ∈ Ioo (symRootLow N I W H g) (symRootHigh N I W H g), 0 < symDrift ν N I W H g y) ∧
    (∀ y, symRootHigh N I W H g < y → symDrift ν N I W H g y < 0) := by
  obtain ⟨hpos, h0, h1, hd⟩ := coexistence_holds (by linarith) hg hW hI hb hcue hH hHl
  exact sym_roots hν hN hI.le hW hpos h0 h1 hd

end
end MindFormal.Tipping
