import MindFormal.Run.RationalContraction
import MindFormal.Tools.CorridorCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
02.20: the contraction corridor's two field conditions from a checked contraction certificate. The
certificate's one-sided checker already bounds μ on each piece's weighted tube around its path; a
second rational check bounds the drift's weighted Lipschitz constant Kw there, and fixes a width
rc that, added to each piece's radius, stays inside the tube. On the weighted tube of width rc
around a certified reference, at every time of the schedule, the drift at the reference's input and
focus then has one-sided constant μ against the reference and Lipschitz constant Kw: the two
conditions `LearningContractionControl` asks of the reference.
-/

namespace MindFormal
open Set
open scoped NNReal

namespace RationalMind

variable {N n : ℕ} {T Λ J : Type} (D : RationalMind N n T Λ J)

/-- 02.20: every time of [0, τ_m) lies in a piece's half-open interval [τ_k, τ_{k+1}). -/
theorem exists_piece_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (D.breaks D.schedule.length)) :
    ∃ k < D.schedule.length, t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1)) := by
  have key : ∀ j, j ≤ D.schedule.length → t < D.breaks j →
      ∃ k < j, t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1)) := by
    intro j
    induction j with
    | zero => intro _ h; rw [breaks_zero, Rat.cast_zero] at h; exact absurd ht.1 (not_le.mpr h)
    | succ j ih =>
      intro hj htj
      by_cases hlt : t < D.breaks j
      · obtain ⟨k, hk, hkt⟩ := ih (by omega) hlt
        exact ⟨k, by omega, hkt⟩
      · exact ⟨j, by omega, le_of_not_gt hlt, htj⟩
  exact key _ le_rfl ht.2

variable [DecidableEq T] [DecidableEq Λ]

/-- 02.20: THE CORRIDOR CHECK, by rational arithmetic only: on every piece the Lipschitz checker
passes with constant Kw on the piece's weighted tube, and the width rc plus the piece's radius is at
most the tube's width. -/
def corridorCheck (C : ContractionCertificate N n T Λ) (Kw rc : ℚ) : Bool :=
  (List.range D.schedule.length).all fun k ↦
    (D.pieceData C.grid k).lipCheck D.stateVars D.driftE C.weight (C.at k).r Kw &&
      decide (rc + (C.at k).ρ ≤ (C.at k).r)

variable [Fintype T] [Fintype Λ]

/-- 02.20: THE CORRIDOR'S FIELD CONDITIONS FROM THE CERTIFICATE. Under `ContractionCertified`, if
the corridor check passes and every piece's one-sided constant is at most μ, then at every time t
of [0, τ_m), for states z, z′ with nonnegative traces within rc of the reference in the weighted
norm, the drift at the reference's input and focus satisfies: a short Euler step moves z and the
reference apart by at most the factor 1 + hμ, and its change from z′ to z is at most Kw‖z − z′‖. -/
theorem certificate_corridor {C : ContractionCertificate N n T Λ}
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0} {R : LearningReference d H}
    (hR : D.ContractionCertified C R) {Kw rc μ : ℚ} (hc : D.corridorCheck C Kw rc = true)
    (hμ : ∀ k < D.schedule.length, (C.at k).μ ≤ μ) :
    ∀ t ∈ Ico (0 : ℝ) (D.breaks D.schedule.length), ∀ z z' : MindState (Fin N) n T Λ,
      (∀ i, 0 ≤ mindTrace z i) → (∀ i, 0 ≤ mindTrace z' i) →
      ‖weightMap C.weight (z - R.path.IccExtend H.coe_nonneg t)‖ ≤ rc →
      ‖weightMap C.weight (z' - R.path.IccExtend H.coe_nonneg t)‖ ≤ rc →
      (∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ‖weightMap C.weight (z - R.path.IccExtend H.coe_nonneg t +
        h • (assembledDrift d (R.input t) (R.mode t) z -
          assembledDrift d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)))‖ ≤
        (1 + h * μ) * ‖weightMap C.weight (z - R.path.IccExtend H.coe_nonneg t)‖) ∧
      ‖weightMap C.weight (assembledDrift d (R.input t) (R.mode t) z -
        assembledDrift d (R.input t) (R.mode t) z')‖ ≤ Kw * ‖z - z'‖ := by
  intro t ht z z' hz hz' hzr hz'r
  have hD := hR.admissible
  have hC := hR.checked
  set m := D.schedule.length with hm
  obtain ⟨k, hk, htk⟩ := D.exists_piece_Ico ht
  have hspec := D.contractionPieceCheck_spec (by
    simp only [contractionCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hC
    exact hC.2 k hk)
  have hcc : (D.pieceData C.grid k).lipCheck D.stateVars D.driftE C.weight (C.at k).r Kw = true ∧
      rc + (C.at k).ρ ≤ (C.at k).r := by
    simp only [corridorCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    exact hc k hk
  have hη : (0 : ℝ) ≤ C.η := by
    simp only [contractionCheck, Bool.and_eq_true, decide_eq_true_eq] at hC
    exact_mod_cast hC.1.1.2
  have hdur : (0 : ℚ) < (D.pieceAt k).dur := by
    have h := hspec.1
    simp only [PieceData.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1
  have hsucc : (D.breaks (k + 1) : ℝ) = D.breaks k + (D.pieceAt k).dur := by
    rw [D.breaks_succ hk]; push_cast; ring
  have hloc : t - D.breaks k ∈ Icc (0 : ℝ) (D.pieceData C.grid k).h := by
    rw [pieceData_h]
    rw [hsucc] at htk
    exact ⟨by linarith [htk.1], by linarith [htk.2]⟩
  have hparam : ∀ v, |Sum.elim (R.input t) (R.mode t) v -
      (D.pieceData C.grid k).paramR (t - D.breaks k) v| ≤ (D.pieceData C.grid k).η := by
    intro v
    rcases v with i | i
    · exact hR.input k hk t htk i
    · change |R.mode t i - reval [(D.pieceAt k).focus i] (t - D.breaks k)| ≤ C.η
      rw [hR.focus k hk t htk i]
      simp only [reval, mul_zero, add_zero, sub_self, abs_zero]
      exact hη
  have hfield (s : MindState (Fin N) n T Λ) (hs : ∀ i, 0 ≤ mindTrace s i) :
      assembledDrift d (R.input t) (R.mode t) s =
        fieldR D.driftE (Sum.elim (R.input t) (R.mode t)) s := by
    funext c
    exact hR.represents _ _ s hs c
  have hpathR : (D.pieceData C.grid k).pathR (t - D.breaks k) = D.approx C.grid k t := by
    funext v; simp [approx, PieceData.pathR, pieceData]
  have henc := D.contraction_certificate_enclosure hR k hk t ⟨htk.1, htk.2.le⟩
  have hin (y : MindState (Fin N) n T Λ)
      (hy : ‖weightMap C.weight (y - R.path.IccExtend H.coe_nonneg t)‖ ≤ rc) :
      ‖weightMap C.weight (y - (D.pieceData C.grid k).pathR (t - D.breaks k))‖ ≤ (C.at k).r := by
    rw [hpathR]
    have hsplit : y - D.approx C.grid k t = (y - R.path.IccExtend H.coe_nonneg t) +
        (R.path.IccExtend H.coe_nonneg t - D.approx C.grid k t) := by abel
    rw [hsplit, map_add]
    refine (norm_add_le _ _).trans ?_
    have h := hcc.2
    have h' : ((rc + (C.at k).ρ : ℚ) : ℝ) ≤ (C.at k).r := by exact_mod_cast h
    push_cast at h'
    linarith
  have hRphys : ∀ i, 0 ≤ mindTrace (R.path.IccExtend H.coe_nonneg t) i := (R.physical _).2
  have hR0 : ‖weightMap C.weight (R.path.IccExtend H.coe_nonneg t -
      R.path.IccExtend H.coe_nonneg t)‖ ≤ rc := by
    rw [sub_self, map_zero, norm_zero]
    exact (norm_nonneg _).trans hzr
  refine ⟨?_, ?_⟩
  · obtain ⟨h₀, hh₀, hosl⟩ := (D.pieceData C.grid k).oslCheck_sound (D.mem_stateVars hD)
      hspec.2.1 hloc hparam (hin z hzr) (hin _ hR0)
    refine ⟨h₀, hh₀, fun h hh ↦ ?_⟩
    have e := hosl h hh
    rw [hfield z hz, hfield _ hRphys]
    refine e.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : ((C.at k).μ : ℝ) ≤ μ := by exact_mod_cast hμ k hk
    nlinarith [hh.1]
  · rw [hfield z hz, hfield z' hz']
    exact (D.pieceData C.grid k).lipCheck_sound (D.mem_stateVars hD) hcc.1 hloc hparam
      (hin z hzr) (hin z' hz'r)

end RationalMind

end MindFormal
