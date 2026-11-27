/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.GapMap
import MindTag

/-! L717 / 12.27.7: zero is a best gap for the complete calibrated RC7 curve. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open A699Shared

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]
  {I : EquationInstance N n V Λ J}

/-- P: carried traces, full mixed links and every competitor row determine
the complete matched-cue target and the same closed-awareness read.
H: admitted RC7 coefficients and fixed calibration; strict loss additionally
uses at least two pairings and an unclipped target at positive threshold/deadline.
C: every entering/final trace and learned-link gap order, the opposite
competitor-pool order and nonincreasing probability. Zero is a best gap,
with zero/one-pairing, clipped and insensitive ties and no interior optimum. -/
@[clause "12.27" 7]
theorem result_12_27_7_L717 (A : InstanceAdmission I) {c i : Fin N} (hci : c ≠ i)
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
    (∀ a b k, 0 ≤ a → a ≤ b → p.entering b k ≤ p.entering a k) ∧
    (∀ a b k, 0 ≤ a → a ≤ b → p.ending b k ≤ p.ending a k) ∧
    (∀ a b k, 0 ≤ a → a ≤ b → p.W b k ≤ p.W a k) ∧
    (∀ a b k, 0 ≤ a → a ≤ b → p.traceIntegral b k ≤ p.traceIntegral a k) ∧
    (∀ a b k, 0 ≤ a → a ≤ b → q.competition a k ≤ q.competition b k) ∧
    (∀ a b k, 0 ≤ a → a < b → p.entering b (k + 1) < p.entering a (k + 1)) ∧
    (∀ a b k, 0 ≤ a → a < b → p.W b (k + 2) < p.W a (k + 2)) ∧
    (∀ k, AntitoneOn
      (fun gap ↦ calibratedRecall I.activity.ν χ α (q.target gap P.delay k) H) (Ici 0)) ∧
    (∀ gap k, 0 ≤ gap → calibratedRecall I.activity.ν χ α (q.target gap P.delay k) H ≤
      calibratedRecall I.activity.ν χ α (q.target 0 P.delay k) H) ∧
    (∀ a b k, 0 ≤ a → a < b → 0 < q.target a P.delay (k + 2) → 0 < α → 0 < H →
      calibratedRecall I.activity.ν χ α (q.target b P.delay (k + 2)) H <
        calibratedRecall I.activity.ν χ α (q.target a P.delay (k + 2)) H) ∧
    (∀ a b, 0 ≤ a → 0 ≤ b → q.target a P.delay 1 = q.target b P.delay 1) ∧
    (∀ gap, q.target gap P.delay 0 = 0) ∧
    (∀ a b k, 0 ≤ a → a ≤ b → q.target a P.delay k = 0 → q.target b P.delay k = 0) ∧
    (∀ a b k, 0 < α → 0 < H →
      (calibratedRecall I.activity.ν χ α (q.target a P.delay k) H =
        calibratedRecall I.activity.ν χ α (q.target b P.delay k) H ↔
        q.target a P.delay k = q.target b P.delay k)) ∧
    (∀ gap k, calibratedRecall I.activity.ν χ 0 (q.target gap P.delay k) H = 1) ∧
    (0 < α → ∀ gap k, calibratedRecall I.activity.ν χ α (q.target gap P.delay k) 0 = 0) := by
  dsimp only
  let q := instanceProbe A C gain l hγ hzlo hzhi
  let p := q.pair
  obtain ⟨hnative, hprob⟩ := native_pairing_probability A hci C gain drive presence residue hγ
    rectify hzlo hzhi hB hα hχ H
  have hp := fun k ↦ q.gap_probability P.delay k hB I.activity.ν_pos hα hχ H
  refine ⟨hnative, hprob, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k ↦ (hp k).1,
    fun gap k hg ↦ (hp k).2.1 gap hg, ?_, ?_,
    fun gap ↦ q.target_gap_zero gap P.delay, ?_, ?_, ?_, ?_⟩
  · intro a b k ha hab; exact p.entering_gap_order ha hab k
  · intro a b k ha hab; exact p.ending_gap_order ha hab k
  · intro a b k ha hab; exact p.W_gap_order ha hab k
  · intro a b k ha hab; exact p.traceIntegral_gap_order ha hab k
  · intro a b k ha hab; exact q.competition_gap_order ha hab k
  · intro a b k ha hab; exact p.entering_gap_strict ha hab k
  · intro a b k ha hab; exact p.W_gap_strict ha hab k
  · exact (hp 0).2.2
  · intro a b ha hb; exact q.target_gap_one ha hb P.delay
  · intro a b k ha hab hz
    apply le_antisymm
    · exact (q.target_gap_order ha hab P.delay k).trans_eq hz
    · exact q.target_nonneg b P.delay k
  · intro a b k ha hH
    exact calibrated_recall_flat_iff hB I.activity.ν_pos ha hχ hH
      (q.target_nonneg a P.delay k) (q.target_nonneg b P.delay k)
  · intro gap k; exact calibratedRecall_zero_threshold _ _ _ _
  · intro ha gap k; exact calibratedRecall_zero_deadline ha

end
end MindFormal.A716RecallConsumers
