/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.CompetitionMap
import MindTag

/-! L717 / 12.27.8: competing cue links penalize the same partner's awareness. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators
open A699Shared

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]
  {I : EquationInstance N n V Λ J}

/-- P: the brought competitor sum enters the complete matched-cue pool
through its evaluated positive coefficient; the trained inhibitory rows remain.
H: admitted RC7 history and fixed calibration, with strictness only at
positive signal/target and positive awareness/deadline.
C: the displayed target derivative, weak/strict/flat probability conditions,
equal-partner substitution and the zero-target noise-floor limit as the sum
grows. This is one named partner's awareness opportunity, not a choice share. -/
@[clause "12.27" 8]
theorem result_12_27_8_L717 (A : InstanceAdmission I) {c i : Fin N} (hci : c ≠ i)
    {P : PairingSchedule} (C : PairingComparison I c i P) {M γR xh : ℝ} {l : Λ}
    (gain : ∀ z, I.gain z = M) (drive : ∀ u q v, I.drive u q v = u + q)
    (presence : ∀ r, I.presence r = r l) (residue : ∀ r, I.residue r = γR * r l)
    (hγ : 0 ≤ γR) (rectify : ∀ z, I.transform.ψ z = max z 0)
    (hzlo : 1 / 2 ≤ xh + I.activity.g) (hzhi : xh + I.activity.g < 1 - I.activity.g)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {χ α : ℝ}
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * I.activity.ν) * α < χ) (H : ℝ≥0) :
    let q := instanceProbe A C gain l hγ hzlo hzhi
    let S := q.signal P.gap P.delay P.count
    let Lc := q.competition P.gap P.count
    let z := xh + I.activity.g
    let e := z / (1 - z) * (I.activity.σ + S + Lc) - S
    let u : Fin N → ℝ := fun j ↦ if j = c then e else 0
    let Tactual := normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift u 0 (C.probeEntry xh)) i
    Tactual = q.target P.gap P.delay P.count ∧
    μ.real {ω | ∃ t ≤ H, α ≤ calibratedReference hB I.activity.ν χ α Tactual 0 H t ω} =
      calibratedRecall I.activity.ν χ α (q.target P.gap P.delay P.count) H ∧
    (∀ k, 0 < q.competitionCoefficient P.gap k) ∧
    (∀ k, q.competition P.gap k = q.competitionCoefficient P.gap k * q.brought) ∧
    (∀ k, q.competitionTarget P.gap P.delay k q.brought = q.target P.gap P.delay k) ∧
    (∀ k Q, 0 ≤ Q → HasDerivAt (q.unclippedCompetition P.gap P.delay k)
      (q.competitionSlope P.gap P.delay k Q) Q) ∧
    (∀ k, AntitoneOn
      (fun Q ↦ calibratedRecall I.activity.ν χ α (q.competitionTarget P.gap P.delay k Q) H)
        (Ici 0)) ∧
    (∀ k, Tendsto
      (fun Q ↦ calibratedRecall I.activity.ν χ α (q.competitionTarget P.gap P.delay k Q) H)
        atTop (𝓝 (calibratedRecall I.activity.ν χ α 0 H))) ∧
    (∀ k Q R, 0 ≤ Q → Q < R → 0 < q.signal P.gap P.delay k →
      0 < q.competitionTarget P.gap P.delay k Q → 0 < α → 0 < H →
      calibratedRecall I.activity.ν χ α (q.competitionTarget P.gap P.delay k R) H <
        calibratedRecall I.activity.ν χ α (q.competitionTarget P.gap P.delay k Q) H) ∧
    (∀ k Q, q.signal P.gap P.delay k = 0 → q.competitionTarget P.gap P.delay k Q = 0) ∧
    (∀ k Q R, 0 ≤ Q → Q ≤ R → q.competitionTarget P.gap P.delay k Q = 0 →
      q.competitionTarget P.gap P.delay k R = 0) ∧
    (∀ k Q R, 0 < α → 0 < H →
      (calibratedRecall I.activity.ν χ α (q.competitionTarget P.gap P.delay k Q) H =
        calibratedRecall I.activity.ν χ α (q.competitionTarget P.gap P.delay k R) H ↔
        q.competitionTarget P.gap P.delay k Q = q.competitionTarget P.gap P.delay k R)) ∧
    (∀ Wcomp, (∀ j ∈ (Finset.univ.erase c).erase i, mindRelation (C.path 0) j c = Wcomp) →
      q.brought = (((Finset.univ.erase c).erase i).card : ℝ) * Wcomp) ∧
    (0 < α → 0 < H → 0 < calibratedRecall I.activity.ν χ α 0 H) ∧
    (∀ k Q, calibratedRecall I.activity.ν χ 0 (q.competitionTarget P.gap P.delay k Q) H = 1) ∧
    (0 < α → ∀ k Q,
      calibratedRecall I.activity.ν χ α (q.competitionTarget P.gap P.delay k Q) 0 = 0) := by
  dsimp only
  let q := instanceProbe A C gain l hγ hzlo hzhi
  obtain ⟨hnative, hprob⟩ := native_pairing_probability A hci C gain drive presence residue hγ
    rectify hzlo hzhi hB hα hχ H
  have hp := fun k ↦ q.competition_probability P.gap_nonneg P.delay k hB
    I.activity.ν_pos hα hχ H
  refine ⟨hnative, hprob, q.competitionCoefficient_pos P.gap, q.competition_linear P.gap,
    q.competition_target_identification P.gap P.delay, ?_, fun k ↦ (hp k).1,
    fun k ↦ (hp k).2.1, fun k ↦ (hp k).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k Q hQ
    exact q.competition_derivative P.gap_nonneg P.delay k hQ
  · intro k Q hS
    exact q.competition_signal_zero P.gap P.delay k hS Q
  · intro k Q R hQ hQR hz
    exact le_antisymm
      ((q.competition_target_order P.gap_nonneg P.delay k hQ (hQ.trans hQR) hQR).trans_eq hz)
      (le_max_right _ _)
  · intro k Q R ha hH
    exact calibrated_recall_flat_iff hB I.activity.ν_pos ha hχ hH (le_max_right _ _)
      (show 0 ≤ q.competitionTarget P.gap P.delay k R by exact le_max_right _ _)
  · intro Wcomp heq
    change (∑ j ∈ (Finset.univ.erase c).erase i, mindRelation (C.path 0) j c) = _
    rw [Finset.sum_congr rfl heq]
    simp
  · intro ha hH
    rw [calibratedRecall_positive ha (show (0 : ℝ) < H from hH)]
    exact (calibrated_passage_uniform_floor (calibratedSource_brownian hB)
      (zeroBrownian_continuous hB) hH I.activity.ν_pos ha hχ).1
  · intro k Q; exact calibratedRecall_zero_threshold _ _ _ _
  · intro ha k Q; exact calibratedRecall_zero_deadline ha

end
end MindFormal.A716RecallConsumers
