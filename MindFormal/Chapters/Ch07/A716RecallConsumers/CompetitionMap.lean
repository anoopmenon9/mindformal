/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.Spacing

/-! The complete competitor load is linear in the brought cue-link sum. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators
open A699Shared

namespace PairProbe

def competitionCoefficient (q : PairProbe) (gap : ℝ) (k : ℕ) : ℝ :=
  q.held * (1 + Real.exp (-q.pair.pred * q.pair.traceIntegral gap k)) / 2

def competitionTarget (q : PairProbe) (gap d : ℝ) (k : ℕ) (Q : ℝ) : ℝ :=
  matchedTarget q.σ q.g (q.held + q.g) (q.signal gap d k)
    (q.competitionCoefficient gap k * Q)

def unclippedCompetition (q : PairProbe) (gap d : ℝ) (k : ℕ) (Q : ℝ) : ℝ :=
  (1 - (q.held + q.g)) * q.signal gap d k /
    (q.σ + q.signal gap d k + q.competitionCoefficient gap k * Q) - q.g

def competitionSlope (q : PairProbe) (gap d : ℝ) (k : ℕ) (Q : ℝ) : ℝ :=
  -((1 - (q.held + q.g)) * q.signal gap d k * q.competitionCoefficient gap k) /
    (q.σ + q.signal gap d k + q.competitionCoefficient gap k * Q) ^ 2

theorem competitionCoefficient_pos (q : PairProbe) (gap : ℝ) (k : ℕ) :
    0 < q.competitionCoefficient gap k := by
  unfold competitionCoefficient
  have := q.held_pos
  positivity

theorem competition_linear (q : PairProbe) (gap : ℝ) (k : ℕ) :
    q.competition gap k = q.competitionCoefficient gap k * q.brought := by
  unfold competition competitionCoefficient
  ring

theorem competition_target_identification (q : PairProbe) (gap d : ℝ) (k : ℕ) :
    q.competitionTarget gap d k q.brought = q.target gap d k := by
  unfold competitionTarget target
  rw [q.competition_linear]

theorem competition_derivative (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (d : ℝ)
    (k : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    HasDerivAt (q.unclippedCompetition gap d k) (q.competitionSlope gap d k Q) Q := by
  have hd : q.σ + q.signal gap d k + q.competitionCoefficient gap k * Q ≠ 0 := by
    have hS := q.signal_nonneg hg d k
    have hΓ := q.competitionCoefficient_pos gap k
    have hσ := q.σ_pos
    positivity
  have hh := ((hasDerivAt_const Q ((1 - (q.held + q.g)) * q.signal gap d k)).div
    (((hasDerivAt_id Q).const_mul (q.competitionCoefficient gap k)).const_add
      (q.σ + q.signal gap d k)) hd).sub_const q.g
  simp only [Pi.div_apply, id_eq, mul_one, zero_mul, zero_sub] at hh
  exact hh

theorem competition_target_order (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (d : ℝ)
    (k : ℕ) : AntitoneOn (q.competitionTarget gap d k) (Ici 0) := by
  intro Q hQ R _ hQR
  exact matchedTarget_order q.σ_pos q.cue_lt_one (q.signal_nonneg hg d k) le_rfl
    (mul_nonneg (q.competitionCoefficient_pos gap k).le hQ)
    (mul_le_mul_of_nonneg_left hQR (q.competitionCoefficient_pos gap k).le)

theorem competition_target_strict (q : PairProbe) {gap Q R : ℝ} (_hg : 0 ≤ gap) (d : ℝ)
    (k : ℕ) (hQ : 0 ≤ Q) (hQR : Q < R) (hS : 0 < q.signal gap d k)
    (hp : 0 < q.competitionTarget gap d k Q) :
    q.competitionTarget gap d k R < q.competitionTarget gap d k Q := by
  have hΓ := q.competitionCoefficient_pos gap k
  have hd : 0 < q.σ + q.signal gap d k + q.competitionCoefficient gap k * Q := by
    have hσ := q.σ_pos
    positivity
  have hd' : 0 < q.σ + q.signal gap d k + q.competitionCoefficient gap k * R := by
    have hσ := q.σ_pos
    have hR : 0 ≤ R := hQ.trans hQR.le
    positivity
  have hn : 0 < (1 - (q.held + q.g)) * q.signal gap d k :=
    mul_pos (sub_pos.mpr q.cue_lt_one) hS
  have hh : (1 - (q.held + q.g)) * q.signal gap d k /
      (q.σ + q.signal gap d k + q.competitionCoefficient gap k * R) <
    (1 - (q.held + q.g)) * q.signal gap d k /
      (q.σ + q.signal gap d k + q.competitionCoefficient gap k * Q) := by
    exact div_lt_div_of_pos_left hn hd (by nlinarith)
  have hp' : 0 < q.unclippedCompetition gap d k Q := by
    simpa only [competitionTarget, matchedTarget, unclippedCompetition, lt_max_iff,
      lt_self_iff_false, or_false] using hp
  change max (q.unclippedCompetition gap d k R) 0 <
    max (q.unclippedCompetition gap d k Q) 0
  rw [max_eq_left hp'.le]
  exact max_lt (by dsimp [unclippedCompetition]; linarith) hp'

theorem competition_target_limit (q : PairProbe) (gap d : ℝ) (k : ℕ) :
    Tendsto (q.competitionTarget gap d k) atTop (𝓝 0) := by
  have hden : Tendsto (fun Q : ℝ ↦
      q.σ + q.signal gap d k + q.competitionCoefficient gap k * Q) atTop atTop := by
    exact tendsto_atTop_add_const_left _ _
      (tendsto_id.const_mul_atTop (q.competitionCoefficient_pos gap k))
  have ht := ((tendsto_const_nhds
    (x := (1 - (q.held + q.g)) * q.signal gap d k)).div_atTop hden).sub_const q.g |>.max
    (tendsto_const_nhds (x := (0 : ℝ)))
  change Tendsto (fun Q : ℝ ↦ max
    ((1 - (q.held + q.g)) * q.signal gap d k /
      (q.σ + q.signal gap d k + q.competitionCoefficient gap k * Q) - q.g) 0)
    atTop (𝓝 0)
  simpa only [zero_sub,
    max_eq_right (neg_nonpos.mpr q.g_pos.le)] using ht

theorem competition_signal_zero (q : PairProbe) (gap d : ℝ) (k : ℕ)
    (hS : q.signal gap d k = 0) (Q : ℝ) : q.competitionTarget gap d k Q = 0 := by
  simp [competitionTarget, matchedTarget, hS, max_eq_right (neg_nonpos.mpr q.g_pos.le)]

theorem competition_probability (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (d : ℝ) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {ν χ α : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (H : ℝ≥0) :
    AntitoneOn (fun Q ↦ calibratedRecall ν χ α (q.competitionTarget gap d k Q) H) (Ici 0) ∧
    Tendsto (fun Q ↦ calibratedRecall ν χ α (q.competitionTarget gap d k Q) H) atTop
      (𝓝 (calibratedRecall ν χ α 0 H)) ∧
    (∀ Q R, 0 ≤ Q → Q < R → 0 < q.signal gap d k → 0 < q.competitionTarget gap d k Q →
      0 < α → 0 < H → calibratedRecall ν χ α (q.competitionTarget gap d k R) H <
        calibratedRecall ν χ α (q.competitionTarget gap d k Q) H) := by
  refine ⟨?_, calibrated_recall_target_limit H hν hα hχ le_rfl
    (q.competition_target_limit gap d k), ?_⟩
  · intro Q hQ R hR hQR
    have hm := (calibrated_recall_target_order hB hν hα hχ H).1
    exact hm (show 0 ≤ q.competitionTarget gap d k R by exact le_max_right _ _)
      (show 0 ≤ q.competitionTarget gap d k Q by exact le_max_right _ _)
      (q.competition_target_order hg d k hQ hR hQR)
  · intro Q R hQ hQR hS hp ha hH
    have hm := (calibrated_recall_target_order hB hν hα hχ H).2 ha hH
    exact hm (show 0 ≤ q.competitionTarget gap d k R by exact le_max_right _ _)
      (show 0 ≤ q.competitionTarget gap d k Q by exact le_max_right _ _)
      (q.competition_target_strict hg d k hQ hQR hS hp)

end PairProbe
end
end MindFormal.A716RecallConsumers
