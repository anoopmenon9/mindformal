import MindFormal.Chapters.Ch17.A654StandardsWhole.Branch

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set A640Standards A640Standards.Tipping
open scoped NNReal ENNReal

variable {N g W I : ℝ} (hN : 0 < N) (hg : 0 < g) (hW : 0 < W)
  (hcue : I < N * g * W * (1 - N * g))

include hN hg hW hcue

theorem branch_bounds (l : ℝ≥0) : 0 ≤ heldBranch N g W I l ∧
    heldBranch N g W I l ≤ heldBranch N g W I 0 := by
  have hw := (width hN hg hW hcue).2.1
  have hf := (width hN hg hW hcue).2.2
  have hzero : heldBranch N g W I 0 = symRootHigh N I W (enter N g I) g := by
    simp [heldBranch,hw.le]
  rw [hzero]
  unfold heldBranch
  split_ifs with h
  · have hx := high_branch hN hg hW hcue h
    have hstart := high_branch hN hg hW hcue hw.le
    refine ⟨(hf.trans_le hx.1).le,(hstart.2.2 _ hx.1).mpr ?_⟩
    rw [← hx.2.1]
    exact le_add_of_nonneg_right l.coe_nonneg
  · exact ⟨le_rfl,(hf.trans_le (high_branch hN hg hW hcue hw.le).1).le⟩

/-- A calibrated exact probability equality is lost immediately along
the changing high branch, even when every positive threshold survives. -/
theorem probability_exact_exit {χ p : ℝ} (hχ : 0 < χ)
    (calibration : heldBranch N g W I 0 = χ * p) :
    FirstExit.outward (fun l ↦ heldBranch N g W I l/χ = p) = 0 := by
  have he : (fun l ↦ heldBranch N g W I l/χ = p) =
      (fun l ↦ heldBranch N g W I l = heldBranch N g W I 0) := by
    funext l
    apply propext
    rw [div_eq_iff hχ.ne',calibration,mul_comm p χ]
  rw [he]
  exact branch_exact_exit hN hg hW hcue

theorem probability_branch {χ p ε : ℝ} (hχ : 0 < χ) (hε : 0 ≤ ε)
    (calibration : heldBranch N g W I 0 = χ * p) :
    ∀ l, |heldBranch N g W I l / χ - p| ≤ ε ↔
      χ * (p - ε) ≤ heldBranch N g W I l := by
  intro l
  have hb := (branch_bounds hN hg hW hcue l).2
  rw [calibration] at hb
  have hup : heldBranch N g W I l / χ - p ≤ ε := by
    have h : heldBranch N g W I l / χ ≤ p + ε :=
      (div_le_iff₀ hχ).mpr (by nlinarith [mul_nonneg hχ.le hε])
    linarith
  rw [abs_le]
  constructor
  · intro he
    have h := (le_div_iff₀ hχ).mp (show p - ε ≤ heldBranch N g W I l / χ by linarith)
    nlinarith
  · intro he
    have h := (le_div_iff₀ hχ).mpr (show (p - ε) * χ ≤ heldBranch N g W I l by nlinarith)
    exact ⟨by linarith,hup⟩

theorem probability_preemption {χ p ε : ℝ} (hχ : 0 < χ) (hε : 0 ≤ ε)
    (calibration : heldBranch N g W I 0 = χ * p)
    (hr : fold N g W I < χ * (p - ε))
    (hs : χ * (p - ε) < symRootHigh N I W (enter N g I) g) :
    FirstExit.outward (fun l ↦ |heldBranch N g W I l / χ - p| ≤ ε) =
      ENNReal.ofReal (barLoad N g W I (χ * (p - ε)) - enter N g I) := by
  have he := (branch_preemption hN hg hW hcue hr hs).2.2.2
  convert he using 1
  congr 1
  funext l
  exact propext (probability_branch hN hg hW hcue hχ hε calibration l)

theorem probability_fold {χ p ε : ℝ} (hχ : 0 < χ) (hε : 0 ≤ ε)
    (calibration : heldBranch N g W I 0 = χ * p)
    (hr : 0 < χ * (p - ε)) (hf : χ * (p - ε) ≤ fold N g W I) :
    FirstExit.outward (fun l ↦ |heldBranch N g W I l / χ - p| ≤ ε) =
      ENNReal.ofReal (leave N g W I - enter N g I) := by
  have he := (branch_below_fold hN hg hW hcue hr hf).2
  convert he using 1
  congr 1
  funext l
  exact propext (probability_branch hN hg hW hcue hχ hε calibration l)

theorem read_no_loss {read : ℝ} (hr : read ≤ 0) :
    FirstExit.outward (fun l ↦ read ≤ heldBranch N g W I l) = ⊤ := by
  apply FirstExit.no_failure
  exact fun l _ ↦ hr.trans (branch_bounds hN hg hW hcue l).1

theorem read_immediate_loss {read : ℝ} (hr : heldBranch N g W I 0 < read) :
    FirstExit.outward (fun l ↦ read ≤ heldBranch N g W I l) = 0 := by
  apply FirstExit.immediate
  intro δ hδ
  exact ⟨δ / 2,half_pos hδ,half_lt_self hδ,
    not_le.mpr ((branch_bounds hN hg hW hcue (δ / 2)).2.trans_lt hr)⟩

def coordination (c l : ℝ≥0) : Fin 2 → Bool := fun _ ↦ decide (c < l)

omit hN hg hW hcue in
theorem coordination_no_loss (c : ℝ≥0) :
    FirstExit.outward (fun l ↦ Games.NashTest (HeldPool.point (coordination c l))
      (fun j ↦ HeldPool.point (coordination c l j))
      (Games.gamePayoff (fun j ↦ HeldPool.point (coordination c l j)) HeldPool.matching)) = ⊤ ∧
    coordination c 0 = (fun _ ↦ false) ∧
    ∀ l, c < l → coordination c l = (fun _ ↦ true) := by
  refine ⟨?_,?_,?_⟩
  · apply FirstExit.no_failure
    intro l _
    rw [HeldPool.point_nash_iff,HeldPool.matching_pure]
    rfl
  · funext j
    simp [coordination]
  · intro l hl
    funext j
    simp [coordination,hl]

end
end MindFormal.A654StandardsWhole
