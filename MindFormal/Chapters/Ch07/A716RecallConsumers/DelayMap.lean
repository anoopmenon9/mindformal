/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.Learning

/-! Delay changes only the carried residue in the complete matched pool. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open A699Shared

theorem matchedTarget_strict_signal {σ g z S S' L : ℝ} (hσ : 0 < σ)
    (hz : z < 1) (hS : 0 ≤ S) (hSS : S < S') (hL : 0 ≤ L)
    (hpos : 0 < matchedTarget σ g z S' L) :
    matchedTarget σ g z S L < matchedTarget σ g z S' L := by
  have hd : 0 < σ + S + L := by linarith
  have hd' : 0 < σ + S' + L := by linarith
  have hh : (1 - z) * S / (σ + S + L) < (1 - z) * S' / (σ + S' + L) := by
    apply (div_lt_div_iff₀ hd hd').mpr
    have hp : 0 < (1 - z) * (S' - S) * (σ + L) := by positivity
    nlinarith
  have hp : 0 < (1 - z) * S' / (σ + S' + L) - g := by
    simpa only [matchedTarget, lt_max_iff, lt_self_iff_false, or_false] using hpos
  dsimp [matchedTarget]
  rw [max_eq_left hp.le]
  exact max_lt (by linarith) hp

namespace PairProbe

def delayFloor (q : PairProbe) (gap : ℝ) (k : ℕ) : ℝ :=
  matchedTarget q.σ q.g (q.held + q.g) (q.held * q.pair.W gap k) (q.competition gap k)

def unclippedDelay (q : PairProbe) (gap : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  (1 - (q.held + q.g)) * q.signal gap d k /
    (q.σ + q.signal gap d k + q.competition gap k) - q.g

def delaySlope (q : PairProbe) (gap : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  -((1 - (q.held + q.g)) * (q.σ + q.competition gap k) * q.pair.lam * q.residue *
    q.pair.ending gap k * Real.exp (-q.pair.lam * d)) /
      (q.σ + q.signal gap d k + q.competition gap k) ^ 2

theorem delay_derivative (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) (d : ℝ) :
    HasDerivAt (q.unclippedDelay gap k) (q.delaySlope gap k d) d := by
  have hS : HasDerivAt (fun d ↦ q.signal gap d k)
      (q.residue * (q.pair.ending gap k * (Real.exp (-q.pair.lam * d) * -q.pair.lam))) d := by
    simpa only [signal, id_eq, mul_one] using
      (((hasDerivAt_id d).const_mul (-q.pair.lam)).exp.const_mul
        (q.pair.ending gap k) |>.const_mul q.residue).const_add (q.held * q.pair.W gap k)
  have hd : q.σ + q.signal gap d k + q.competition gap k ≠ 0 :=
    ne_of_gt (by linarith [q.σ_pos, q.signal_nonneg hg d k, q.competition_nonneg gap k])
  have hh := ((hS.const_mul (1 - (q.held + q.g))).div
    ((hS.const_add q.σ).add_const (q.competition gap k)) hd).sub_const q.g
  simp only [Pi.div_apply] at hh
  change HasDerivAt (q.unclippedDelay gap k) _ d at hh
  convert hh using 1
  unfold delaySlope
  congr 1
  ring

theorem signal_delay_order (q : PairProbe) {gap a b : ℝ} (hg : 0 ≤ gap)
    (hab : a ≤ b) (k : ℕ) : q.signal gap b k ≤ q.signal gap a k := by
  have he : Real.exp (-q.pair.lam * b) ≤ Real.exp (-q.pair.lam * a) :=
    Real.exp_le_exp.mpr (by nlinarith [q.pair.lam_pos])
  simpa only [signal, add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (q.pair.ending_nonneg hg k)) q.residue_nonneg)
      (q.held * q.pair.W gap k)

theorem target_delay_order (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) :
    Antitone (fun d ↦ q.target gap d k) := by
  intro a b hab
  exact matchedTarget_order q.σ_pos q.cue_lt_one (q.signal_nonneg hg b k)
    (q.signal_delay_order hg hab k) (q.competition_nonneg gap k) le_rfl

theorem target_delay_strict (q : PairProbe) {gap a b : ℝ} (hg : 0 ≤ gap) (k : ℕ)
    (hab : a < b) (hr : 0 < q.residue * q.pair.ending gap k)
    (hp : 0 < q.target gap a k) : q.target gap b k < q.target gap a k := by
  have he : Real.exp (-q.pair.lam * b) < Real.exp (-q.pair.lam * a) :=
    Real.exp_lt_exp.mpr (by nlinarith [q.pair.lam_pos])
  have hs : q.signal gap b k < q.signal gap a k := by
    have := mul_lt_mul_of_pos_left he hr
    dsimp [signal]
    nlinarith
  exact matchedTarget_strict_signal q.σ_pos q.cue_lt_one (q.signal_nonneg hg b k) hs
    (q.competition_nonneg gap k) hp

theorem target_delay_limit (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) :
    Tendsto (fun d ↦ q.target gap d k) atTop (𝓝 (q.delayFloor gap k)) := by
  have he : Tendsto (fun d : ℝ ↦ Real.exp (-q.pair.lam * d)) atTop (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop q.pair.lam_pos) using 1
    ext d; simp only [id_eq]; congr 1; ring
  have hs : Tendsto (fun d ↦ q.signal gap d k) atTop (𝓝 (q.held * q.pair.W gap k)) := by
    simpa only [signal, mul_zero, add_zero] using
      tendsto_const_nhds.add ((he.const_mul (q.pair.ending gap k)).const_mul q.residue)
  have hd : q.σ + q.held * q.pair.W gap k + q.competition gap k ≠ 0 := by
    have hw := (q.pair.W_bounds hg k).1
    have hh := q.held_pos
    have hc := q.competition_nonneg gap k
    have hσ := q.σ_pos
    positivity
  exact (((hs.const_mul (1 - (q.held + q.g))).div
    ((hs.const_add q.σ).add_const (q.competition gap k)) hd).sub_const q.g).max
      tendsto_const_nhds

theorem residue_zero_delay (q : PairProbe) (hz : q.residue = 0) (gap d : ℝ) (k : ℕ) :
    q.target gap d k = q.delayFloor gap k := by
  simp [target, signal, hz, delayFloor]

theorem delay_clipped_flat (q : PairProbe) {gap a b : ℝ} (hg : 0 ≤ gap)
    (hab : a ≤ b) (k : ℕ) (hz : q.target gap a k = 0) : q.target gap b k = 0 := by
  apply le_antisymm
  · simpa only [hz] using q.target_delay_order hg k hab
  · exact le_max_right _ _

theorem delay_probability (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {ν χ α : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (H : ℝ≥0) :
    Antitone (fun d ↦ calibratedRecall ν χ α (q.target gap d k) H) ∧
    Tendsto (fun d ↦ calibratedRecall ν χ α (q.target gap d k) H) atTop
      (𝓝 (calibratedRecall ν χ α (q.delayFloor gap k) H)) ∧
    (∀ a b, a < b → 0 < q.residue * q.pair.ending gap k → 0 < q.target gap a k →
      0 < α → 0 < H → calibratedRecall ν χ α (q.target gap b k) H <
        calibratedRecall ν χ α (q.target gap a k) H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have hm := (calibrated_recall_target_order hB hν hα hχ H).1
    exact hm (q.target_nonneg gap b k) (q.target_nonneg gap a k)
      (q.target_delay_order hg k hab)
  · exact calibrated_recall_target_limit H hν hα hχ (le_max_right _ _)
      (q.target_delay_limit hg k)
  · intro a b hab hr hp ha hH
    have hm := (calibrated_recall_target_order hB hν hα hχ H).2 ha hH
    exact hm (q.target_nonneg gap b k) (q.target_nonneg gap a k)
      (q.target_delay_strict hg k hab hr hp)

end PairProbe
end
end MindFormal.A716RecallConsumers
