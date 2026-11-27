/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.PairLimits
import MindFormal.Tools.A699Shared.CalibratedCurves
/-! Complete matched-cue pool: every trained competitor remains in its load. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
open scoped NNReal Topology BigOperators
open A699Shared

def matchedTarget (σ g z S L : ℝ) : ℝ := max ((1 - z) * S / (σ + S + L) - g) 0

theorem matchedTarget_order {σ g z S S' L L' : ℝ} (hσ : 0 < σ) (hz : z < 1)
    (hS : 0 ≤ S) (hSS : S ≤ S') (hL' : 0 ≤ L') (hLL : L' ≤ L) :
    matchedTarget σ g z S L ≤ matchedTarget σ g z S' L' := by
  apply max_le_max _ le_rfl
  apply sub_le_sub_right
  have hden : 0 < σ + S + L := by linarith
  have hden' : 0 < σ + S' + L' := by linarith
  apply (div_le_div_iff₀ hden hden').mpr
  have h0 : 0 ≤ 1 - z := by linarith
  have h1 : 0 ≤ (S' - S) * (σ + L') := mul_nonneg (sub_nonneg.mpr hSS) (by linarith)
  have h2 : 0 ≤ S' * (L - L') := mul_nonneg (by linarith) (sub_nonneg.mpr hLL)
  nlinarith

structure PairProbe where
  pair : PairCoefficients
  σ : ℝ
  g : ℝ
  held : ℝ
  residue : ℝ
  brought : ℝ
  σ_pos : 0 < σ
  g_pos : 0 < g
  g_lt_half : g < 1 / 2
  cue_lower : 1 / 2 ≤ held + g
  cue_upper : held + g < 1 - g
  residue_nonneg : 0 ≤ residue
  brought_nonneg : 0 ≤ brought

namespace PairProbe

def signal (q : PairProbe) (gap delay : ℝ) (k : ℕ) : ℝ :=
  q.held * q.pair.W gap k + q.residue * (q.pair.ending gap k * Real.exp (-q.pair.lam * delay))
def competition (q : PairProbe) (gap : ℝ) (k : ℕ) : ℝ :=
  q.held * (q.brought / 2 * (1 + Real.exp (-q.pair.pred * q.pair.traceIntegral gap k)))
def target (q : PairProbe) (gap delay : ℝ) (k : ℕ) : ℝ :=
  matchedTarget q.σ q.g (q.held + q.g) (q.signal gap delay k) (q.competition gap k)
def signalLimit (q : PairProbe) (gap delay : ℝ) : ℝ := q.held * q.pair.WLimit gap +
  q.residue * (q.pair.endingLimit gap * Real.exp (-q.pair.lam * delay))
def targetLimit (q : PairProbe) (gap delay : ℝ) : ℝ :=
  matchedTarget q.σ q.g (q.held + q.g) (q.signalLimit gap delay) (q.held * q.brought / 2)

theorem target_nonneg (q : PairProbe) (gap delay : ℝ) (k : ℕ) :
    0 ≤ q.target gap delay k := by
  unfold target matchedTarget
  exact le_max_right _ _

theorem held_pos (q : PairProbe) : 0 < q.held := by linarith [q.cue_lower, q.g_lt_half]
theorem cue_lt_one (q : PairProbe) : q.held + q.g < 1 := by linarith [q.cue_upper, q.g_pos]

theorem signal_nonneg (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (delay : ℝ) (k : ℕ) :
    0 ≤ q.signal gap delay k :=
  add_nonneg (mul_nonneg q.held_pos.le (q.pair.W_bounds hg k).1)
    (mul_nonneg q.residue_nonneg (mul_nonneg (q.pair.ending_nonneg hg k) (Real.exp_pos _).le))

theorem competition_nonneg (q : PairProbe) (gap : ℝ) (k : ℕ) : 0 ≤ q.competition gap k := by
  have hh := q.held_pos
  have hb := q.brought_nonneg
  dsimp [competition]
  positivity

theorem signal_count_order (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (delay : ℝ) :
    Monotone (q.signal gap delay) := by
  intro k m hkm
  exact add_le_add
    (mul_le_mul_of_nonneg_left (q.pair.W_count_order hg hkm) q.held_pos.le)
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (q.pair.ending_count_order hg hkm) (Real.exp_pos _).le)
      q.residue_nonneg)

theorem competition_count_order (q : PairProbe) (gap : ℝ) (hg : 0 ≤ gap) :
    Antitone (q.competition gap) := by
  intro k m hkm
  have he : Real.exp (-q.pair.pred * q.pair.traceIntegral gap m) ≤
      Real.exp (-q.pair.pred * q.pair.traceIntegral gap k) :=
    Real.exp_le_exp.mpr (by nlinarith [q.pair.traceIntegral_count_order hg hkm, q.pair.pred_pos])
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith :
      1 + Real.exp (-q.pair.pred * q.pair.traceIntegral gap m) ≤
        1 + Real.exp (-q.pair.pred * q.pair.traceIntegral gap k))
      (div_nonneg q.brought_nonneg (by norm_num)))
    q.held_pos.le

theorem target_count_order (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (delay : ℝ) :
    Monotone (q.target gap delay) := by
  intro k m hkm
  exact matchedTarget_order q.σ_pos q.cue_lt_one (q.signal_nonneg hg delay k)
    (q.signal_count_order hg delay hkm) (q.competition_nonneg gap m)
    (q.competition_count_order gap hg hkm)

theorem signal_gap_order (q : PairProbe) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (delay : ℝ) (k : ℕ) : q.signal b delay k ≤ q.signal a delay k := by
  exact add_le_add
    (mul_le_mul_of_nonneg_left (q.pair.W_gap_order ha hab k) q.held_pos.le)
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (q.pair.ending_gap_order ha hab k) (Real.exp_pos _).le)
      q.residue_nonneg)

theorem competition_gap_order (q : PairProbe) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k : ℕ) : q.competition a k ≤ q.competition b k := by
  have he : Real.exp (-q.pair.pred * q.pair.traceIntegral a k) ≤
      Real.exp (-q.pair.pred * q.pair.traceIntegral b k) :=
    Real.exp_le_exp.mpr (by nlinarith [q.pair.traceIntegral_gap_order ha hab k, q.pair.pred_pos])
  dsimp [competition]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg q.brought_nonneg (by norm_num))) q.held_pos.le

theorem target_gap_order (q : PairProbe) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (delay : ℝ) (k : ℕ) : q.target b delay k ≤ q.target a delay k :=
  matchedTarget_order q.σ_pos q.cue_lt_one (q.signal_nonneg (ha.trans hab) delay k)
    (q.signal_gap_order ha hab delay k) (q.competition_nonneg a k)
    (q.competition_gap_order ha hab k)

theorem competition_limit (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) :
    Tendsto (q.competition gap) atTop (𝓝 (q.held * q.brought / 2)) := by
  have he : Tendsto (fun k ↦ Real.exp (-q.pair.pred * q.pair.traceIntegral gap k)) atTop (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((q.pair.traceIntegral_limit hg).const_mul_atTop q.pair.pred_pos) using 1
    ext k
    congr 1
    ring
  have hc : Tendsto (fun k ↦ q.held * (q.brought / 2 *
      (1 + Real.exp (-q.pair.pred * q.pair.traceIntegral gap k)))) atTop
      (𝓝 (q.held * (q.brought / 2 * (1 + 0)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.add he))
  have hval : q.held * (q.brought / 2 * (1 + (0 : ℝ))) = q.held * q.brought / 2 := by ring
  rw [hval] at hc
  exact hc

theorem signal_limit (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (delay : ℝ) :
    Tendsto (q.signal gap delay) atTop (𝓝 (q.signalLimit gap delay)) :=
  ((q.pair.W_limit hg).const_mul q.held).add
    (((q.pair.ending_limit hg).mul_const (Real.exp (-q.pair.lam * delay))).const_mul q.residue)

theorem signalLimit_nonneg (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (delay : ℝ) :
    0 ≤ q.signalLimit gap delay :=
  isClosed_Ici.mem_of_tendsto (q.signal_limit hg delay)
    (Filter.Eventually.of_forall (q.signal_nonneg hg delay))

theorem target_limit (q : PairProbe) {gap : ℝ} (hg : 0 ≤ gap) (delay : ℝ) :
    Tendsto (q.target gap delay) atTop (𝓝 (q.targetLimit gap delay)) := by
  have hs := q.signal_limit hg delay
  have hl := q.competition_limit hg
  have hd : q.σ + q.signalLimit gap delay + q.held * q.brought / 2 ≠ 0 := by
    have := q.signalLimit_nonneg hg delay
    have hh := q.held_pos
    have hb := q.brought_nonneg
    have hσ := q.σ_pos
    positivity
  exact (((hs.const_mul (1 - (q.held + q.g))).div
    ((tendsto_const_nhds.add hs).add hl) hd).sub_const q.g).max tendsto_const_nhds

end PairProbe
end
end MindFormal.A716RecallConsumers
