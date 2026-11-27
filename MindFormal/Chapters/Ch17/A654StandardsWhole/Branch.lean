import MindFormal.Chapters.Ch17.A640Standards.BasinTests
import MindFormal.Tools.A654StandardsWhole.Exits

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set A640Standards A640Standards.Tipping
open scoped NNReal ENNReal

/-- The actual root on the entire high branch, including the double
root. Membership is derived from the original quadratic and its inverse. -/
theorem high_branch {N g W I H : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g)) (hH : H ≤ leave N g W I) :
    fold N g W I ≤ symRootHigh N I W H g ∧
    H = barLoad N g W I (symRootHigh N I W H g) ∧
    ∀ read, fold N g W I ≤ read →
      (read ≤ symRootHigh N I W H g ↔ H ≤ barLoad N g W I read) := by
  have ha : 0 < N ^ 2 * W := mul_pos (sq_pos_of_pos hN) hW
  have h2a : 0 < 2 * (N ^ 2 * W) := mul_pos (by norm_num) ha
  have hf : 0 < fold N g W I := (width hN hg hW hcue).2.2
  have hq : 0 < Q N g W I := lt_trans (by positivity) (radical hN hg hW hcue).2
  have ho : leave N g W I < otherFold N g W I := by
    unfold leave otherFold; nlinarith [mul_pos hN hq]
  have hd : 0 ≤ symD1 N I W H g ^ 2 - 4 * (N ^ 2 * W) * symD0 N I H g := by
    rw [discriminant hN hg hW hcue]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hH)
      (sub_nonpos.mpr (hH.trans ho.le))
  have hid : -symD1 N I W H g = 2 * (N ^ 2 * W) * fold N g W I +
      leave N g W I - H := by
    unfold symD1 fold leave
    field_simp
    ring
  have hx : fold N g W I ≤ symRootHigh N I W H g := by
    unfold symRootHigh
    apply (le_div_iff₀ h2a).mpr
    rw [hid]
    nlinarith [Real.sqrt_nonneg (symD1 N I W H g ^ 2 - 4 * (N ^ 2 * W) * symD0 N I H g)]
  have hp : N ^ 2 * W * symRootHigh N I W H g ^ 2 +
      symD1 N I W H g * symRootHigh N I W H g + symD0 N I H g = 0 := by
    have hr := Real.sq_sqrt hd
    unfold symRootHigh
    generalize Real.sqrt (symD1 N I W H g ^ 2 -
      4 * (N ^ 2 * W) * symD0 N I H g) = r at hr ⊢
    field_simp
    nlinarith only [hr]
  have he := (bar_load_iff (add_pos hg (hf.trans_le hx)).ne').mp hp
  refine ⟨hx, he, fun read hr ↦ ?_⟩
  conv_rhs => rw [he]
  have anti := high_load_strictAnti hN hg hW hcue
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact (anti hr hx h).le
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (anti hx hr (lt_of_not_ge hn))

/-- Load is measured from the entry boundary. The held comparison follows
the high branch through its fold and reaches zero strictly outward. -/
def heldBranch (N g W I : ℝ) (l : ℝ≥0) : ℝ :=
  if enter N g I + (l : ℝ) ≤ leave N g W I then
    symRootHigh N I W (enter N g I + (l : ℝ)) g else 0

theorem branch_preemption {N g W I read : ℝ}
    (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g))
    (hr : fold N g W I < read)
    (hs : read < symRootHigh N I W (enter N g I) g) :
    0 < barLoad N g W I read - enter N g I ∧
    barLoad N g W I read - enter N g I < leave N g W I - enter N g I ∧
    (∀ l, read ≤ heldBranch N g W I l ↔
      (l : ℝ) ≤ barLoad N g W I read - enter N g I) ∧
    FirstExit.outward (fun l ↦ read ≤ heldBranch N g W I l) =
      ENNReal.ofReal (barLoad N g W I read - enter N g I) := by
  have hf := (width hN hg hW hcue).2.2
  have hb := bar_between hN hg hW hcue hr hs
  have hc : 0 < barLoad N g W I read - enter N g I := sub_pos.mpr hb.1
  have ht (l : ℝ≥0) : read ≤ heldBranch N g W I l ↔
      (l : ℝ) ≤ barLoad N g W I read - enter N g I := by
    unfold heldBranch
    split_ifs with h
    · rw [(high_branch hN hg hW hcue h).2.2 read hr.le]
      exact (le_sub_iff_add_le').symm
    · constructor
      · intro hh; linarith [hf]
      · intro hh
        exact False.elim (h (by linarith [hb.2]))
  refine ⟨hc, by linarith [hb.2], ht, ?_⟩
  have he : ENNReal.ofReal (barLoad N g W I read - enter N g I) =
      (↑(NNReal.mk (barLoad N g W I read - enter N g I) hc.le) : ℝ≥0∞) := by
    rw [ENNReal.ofReal]; congr 1; exact Real.toNNReal_of_nonneg hc.le
  rw [he]
  apply FirstExit.cutoff
  intro l _
  exact ht l

theorem branch_below_fold {N g W I read : ℝ}
    (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g))
    (hr : 0 < read) (hf : read ≤ fold N g W I) :
    (∀ l, read ≤ heldBranch N g W I l ↔
      (l : ℝ) ≤ leave N g W I - enter N g I) ∧
    FirstExit.outward (fun l ↦ read ≤ heldBranch N g W I l) =
      ENNReal.ofReal (leave N g W I - enter N g I) := by
  have hw : 0 < leave N g W I - enter N g I := sub_pos.mpr (width hN hg hW hcue).2.1
  have ht (l : ℝ≥0) : read ≤ heldBranch N g W I l ↔
      (l : ℝ) ≤ leave N g W I - enter N g I := by
    unfold heldBranch
    split_ifs with h
    · exact iff_of_true (hf.trans (high_branch hN hg hW hcue h).1) (by linarith)
    · exact iff_of_false (not_le_of_gt hr) (by linarith)
  refine ⟨ht, ?_⟩
  have he : ENNReal.ofReal (leave N g W I - enter N g I) =
      (↑(NNReal.mk (leave N g W I - enter N g I) hw.le) : ℝ≥0∞) := by
    rw [ENNReal.ofReal]; congr 1; exact Real.toNNReal_of_nonneg hw.le
  rw [he]
  apply FirstExit.cutoff
  intro l _
  exact ht l

theorem branch_exact_exit {N g W I : ℝ}
    (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
    (hcue : I < N * g * W * (1 - N * g)) :
    FirstExit.outward (fun l ↦ heldBranch N g W I l=heldBranch N g W I 0)=0 := by
  have hw := (width hN hg hW hcue).2.1
  have hstart := high_branch hN hg hW hcue hw.le
  have he0 : heldBranch N g W I 0=symRootHigh N I W (enter N g I) g := by
    simp only [heldBranch, NNReal.coe_zero, add_zero, ite_eq_left hw.le]
  have hpositive : 0 < symRootHigh N I W (enter N g I) g :=
    (width hN hg hW hcue).2.2.trans_le hstart.1
  apply FirstExit.immediate
  intro δ hδ
  refine ⟨δ/2, half_pos hδ, half_lt_self hδ, ?_⟩
  rw [he0]
  unfold heldBranch
  split_ifs with h
  · intro he
    have hload := (high_branch hN hg hW hcue h).2.1
    rw [he, ← hstart.2.1] at hload
    have hd : (0 : ℝ) < ((δ/2 : ℝ≥0) : ℝ) := half_pos hδ
    linarith
  · exact ne_of_lt hpositive

end
end MindFormal.A654StandardsWhole
