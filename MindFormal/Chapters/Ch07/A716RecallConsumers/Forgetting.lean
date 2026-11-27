/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.DelayMap
import MindTag

/-! L717 / 12.27.6: forgetting in the same native calibrated matched-cue read. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open A699Shared

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]
  {I : EquationInstance N n V Λ J}

/-- P: the complete pairing-history pool identifies the named partner's
fixed-calibration probability; only its carried residue varies with delay.
H: the admitted RC7 coefficients, full matched-cue comparison and calibration
margin, with positive-threshold/deadline and positive-target conditions only
on the corresponding strict branches.
C: nonincreasing delay response, the unclipped derivative, strict and flat
cases including zero residue, and the explicit retained-link probability
floor. Every learned link is retained; the whole probability is not exponential. -/
@[clause "12.27" 6]
theorem result_12_27_6_L717 (A : InstanceAdmission I) {c i : Fin N} (hci : c ≠ i)
    {P : PairingSchedule} (C : PairingComparison I c i P) {M γR xh : ℝ} {l : Λ}
    (gain : ∀ z, I.gain z = M) (drive : ∀ u q v, I.drive u q v = u + q)
    (presence : ∀ r, I.presence r = r l) (residue : ∀ r, I.residue r = γR * r l)
    (hγ : 0 ≤ γR) (rectify : ∀ z, I.transform.ψ z = max z 0)
    (hzlo : 1 / 2 ≤ xh + I.activity.g) (hzhi : xh + I.activity.g < 1 - I.activity.g)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {χ α : ℝ}
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * I.activity.ν) * α < χ) (H : ℝ≥0) :
    let q := instanceProbe A C gain l hγ hzlo hzhi
    let p := q.pair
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
    (∀ k d, HasDerivAt (q.unclippedDelay P.gap k) (q.delaySlope P.gap k d) d) ∧
    (∀ k, Antitone (fun d ↦ q.target P.gap d k)) ∧
    (∀ k, Antitone (fun d ↦ calibratedRecall I.activity.ν χ α (q.target P.gap d k) H)) ∧
    (∀ k, Tendsto (fun d ↦ calibratedRecall I.activity.ν χ α (q.target P.gap d k) H) atTop
      (𝓝 (calibratedRecall I.activity.ν χ α (q.delayFloor P.gap k) H))) ∧
    (∀ k a b, a < b → 0 < q.residue * p.ending P.gap k → 0 < q.target P.gap a k →
      0 < α → 0 < H → calibratedRecall I.activity.ν χ α (q.target P.gap b k) H <
        calibratedRecall I.activity.ν χ α (q.target P.gap a k) H) ∧
    (γR = 0 → ∀ k d, q.target P.gap d k = q.delayFloor P.gap k) ∧
    (∀ k a b, a ≤ b → q.target P.gap a k = 0 → q.target P.gap b k = 0) ∧
    (∀ k a b, 0 < α → 0 < H →
      (calibratedRecall I.activity.ν χ α (q.target P.gap a k) H =
        calibratedRecall I.activity.ν χ α (q.target P.gap b k) H ↔
        q.target P.gap a k = q.target P.gap b k)) ∧
    (∀ k, q.delayFloor P.gap k = 0 →
      calibratedRecall I.activity.ν χ α (q.delayFloor P.gap k) H =
        calibratedRecall I.activity.ν χ α 0 H) ∧
    (∀ k d, calibratedRecall I.activity.ν χ 0 (q.target P.gap d k) H = 1) ∧
    (0 < α → ∀ k d, calibratedRecall I.activity.ν χ α (q.target P.gap d k) 0 = 0) ∧
    (∀ a b, 0 ≤ a → a ≤ b → (∀ w ∈ Ico a b, ¬ P.Paired w) →
      ∀ j h, mindRelation (C.path b) j h = mindRelation (C.path a) j h) := by
  dsimp only
  let q := instanceProbe A C gain l hγ hzlo hzhi
  obtain ⟨hnative, hprob⟩ := native_pairing_probability A hci C gain drive presence residue hγ
    rectify hzlo hzhi hB hα hχ H
  have hp := fun k ↦ q.delay_probability P.gap_nonneg k hB I.activity.ν_pos hα hχ H
  refine ⟨hnative, hprob, q.delay_derivative P.gap_nonneg, q.target_delay_order P.gap_nonneg,
    fun k ↦ (hp k).1, fun k ↦ (hp k).2.1, fun k ↦ (hp k).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz k d
    exact q.residue_zero_delay hz P.gap d k
  · intro k a b hab hz
    exact q.delay_clipped_flat P.gap_nonneg hab k hz
  · intro k a b ha hH
    exact calibrated_recall_flat_iff hB I.activity.ν_pos ha hχ hH
      (q.target_nonneg P.gap a k) (q.target_nonneg P.gap b k)
  · intro k hz
    rw [hz]
  · intro k d
    exact calibratedRecall_zero_threshold _ _ _ _
  · intro ha k d
    exact calibratedRecall_zero_deadline ha
  · intro a b ha hab hw j h
    exact C.relation_const hci gain drive presence ha hab hw j h

end
end MindFormal.A716RecallConsumers
