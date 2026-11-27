/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.Forgetting
import MindFormal.Tools.A716RecallConsumers.LinearStrict

/-! Strict loss of carried trace and mixed links when the intervening gap grows. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open A699Shared

namespace PairCoefficients

theorem flow_trace_strict (p : PairCoefficients) {r s w t : ℝ}
    (hr : r ∈ Icc 0 p.x) (hrs : r < s) (hw : w ∈ Icc 0 p.equilibrium)
    (ht : 0 < t) : p.flow r w t < p.flow s w t := by
  have hn : 0 < p.flow s w t - p.flow r w t := by
    apply linear_pos_of_derivative
      (a := fun v ↦ p.pred * p.trace s v + p.bind)
      (f := fun v ↦ (p.incoming - p.pred * p.flow r w v) * (p.trace s v - p.trace r v))
      (continuous_const.mul (p.trace_continuous s) |>.add continuous_const) ht
      ((p.flow_continuous s w).sub (p.flow_continuous r w)).continuousOn
    · intro v _
      convert (p.flow_derivative s w v).sub (p.flow_derivative r w v) using 1
      simp only [Pi.sub_apply]
      ring
    · simp
    · intro v hv
      apply mul_pos
      · have hb := (p.flow_bounds hr hw hv.1.le).2
        have he := p.equilibrium_slope
        have hp := div_pos (mul_pos p.incoming_pos p.bind_pos) p.total_pos
        nlinarith [p.pred_pos]
      · exact sub_pos.mpr (p.trace_strict hrs v)
  linarith

theorem entering_gap_strict (p : PairCoefficients) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (k : ℕ) : p.entering b (k + 1) < p.entering a (k + 1) := by
  have hb := ha.trans hab.le
  have hd : p.gapDecay b < p.gapDecay a :=
    Real.exp_lt_exp.mpr (by nlinarith [p.lam_pos])
  obtain ⟨hp0, hp1, _, _, _⟩ := p.decay_bounds ha
  have hw := p.entering_gap_order ha hab.le k
  have hbase : 0 < p.x * (1 - p.pairDecay) + p.entering b k * p.pairDecay := by
    have hx := p.x_pos
    have hr := (p.entering_bounds hb k).1
    positivity
  rw [p.entering_succ hb, p.entering_succ ha]
  calc
    _ < (p.x * (1 - p.pairDecay) + p.entering b k * p.pairDecay) * p.gapDecay a :=
      mul_lt_mul_of_pos_left hd hbase
    _ ≤ _ := by gcongr

theorem W_gap_strict (p : PairCoefficients) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k : ℕ) :
    p.W b (k + 2) < p.W a (k + 2) := by
  calc
    p.W b (k + 2) = p.flow (p.entering b (k + 1)) (p.W b (k + 1)) p.L :=
      p.W_succ b (k + 1)
    _ <
        p.flow (p.entering a (k + 1)) (p.W b (k + 1)) p.L :=
      p.flow_trace_strict (p.entering_bounds (ha.trans hab.le) _)
        (p.entering_gap_strict ha hab k) (p.W_bounds (ha.trans hab.le) _) p.L_pos
    _ ≤ p.flow (p.entering a (k + 1)) (p.W a (k + 1)) p.L :=
      p.flow_initial_order _ (p.W_gap_order ha hab.le _) _
    _ = p.W a (k + 2) := (p.W_succ a (k + 1)).symm

theorem W_one (p : PairCoefficients) (gap : ℝ) : p.W gap 1 = p.flow 0 0 p.L := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, p.W_succ]
  simp

end PairCoefficients

theorem matchedTarget_strict {σ g z S S' L L' : ℝ} (hσ : 0 < σ)
    (hz : z < 1) (hS : 0 ≤ S) (hSS : S < S') (hL' : 0 ≤ L') (hLL : L' ≤ L)
    (hpos : 0 < matchedTarget σ g z S' L') :
    matchedTarget σ g z S L < matchedTarget σ g z S' L' := by
  have hd : 0 < σ + S + L := by linarith
  have hd' : 0 < σ + S' + L' := by linarith
  have hh : (1 - z) * S / (σ + S + L) < (1 - z) * S' / (σ + S' + L') := by
    apply (div_lt_div_iff₀ hd hd').mpr
    have hp : 0 < (S' - S) * (σ + L') := by positivity
    have hq : 0 ≤ S' * (L - L') := mul_nonneg (by linarith) (by linarith)
    have hz' : 0 < 1 - z := by linarith
    nlinarith [mul_pos hz' (show 0 < (S' - S) * (σ + L') + S' * (L - L') by linarith)]
  have hp : 0 < (1 - z) * S' / (σ + S' + L') - g := by
    simpa only [matchedTarget, lt_max_iff, lt_self_iff_false, or_false] using hpos
  dsimp [matchedTarget]
  rw [max_eq_left hp.le]
  exact max_lt (by linarith) hp

namespace PairProbe

theorem signal_gap_strict (q : PairProbe) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (d : ℝ) (k : ℕ) : q.signal b d (k + 2) < q.signal a d (k + 2) := by
  have hw := mul_lt_mul_of_pos_left (q.pair.W_gap_strict ha hab k) q.held_pos
  have hr := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (q.pair.ending_gap_order ha hab.le (k + 2))
      (Real.exp_pos (-q.pair.lam * d)).le) q.residue_nonneg
  exact add_lt_add_of_lt_of_le hw hr

theorem target_gap_strict (q : PairProbe) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (d : ℝ) (k : ℕ) (hp : 0 < q.target a d (k + 2)) :
    q.target b d (k + 2) < q.target a d (k + 2) :=
  matchedTarget_strict q.σ_pos q.cue_lt_one (q.signal_nonneg (ha.trans hab.le) d _)
    (q.signal_gap_strict ha hab d k) (q.competition_nonneg a _)
    (q.competition_gap_order ha hab.le _) hp

theorem target_gap_one (q : PairProbe) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℝ) :
    q.target a d 1 = q.target b d 1 := by
  unfold target signal competition
  rw [q.pair.W_one, q.pair.W_one, q.pair.ending_succ ha 0, q.pair.ending_succ hb 0,
    q.pair.traceIntegral_sum ha 1, q.pair.traceIntegral_sum hb 1]
  simp

theorem target_gap_zero (q : PairProbe) (gap d : ℝ) : q.target gap d 0 = 0 := by
  simp [target, signal, matchedTarget, max_eq_right (neg_nonpos.mpr q.g_pos.le)]

theorem gap_probability (q : PairProbe) (d : ℝ) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {ν χ α : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (H : ℝ≥0) :
    AntitoneOn (fun gap ↦ calibratedRecall ν χ α (q.target gap d k) H) (Ici 0) ∧
    (∀ b, 0 ≤ b → calibratedRecall ν χ α (q.target b d k) H ≤
      calibratedRecall ν χ α (q.target 0 d k) H) ∧
    (∀ a b m, 0 ≤ a → a < b → 0 < q.target a d (m + 2) → 0 < α → 0 < H →
      calibratedRecall ν χ α (q.target b d (m + 2)) H <
        calibratedRecall ν χ α (q.target a d (m + 2)) H) := by
  have hm := (calibrated_recall_target_order hB hν hα hχ H).1
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b _ hab
    exact hm (q.target_nonneg b d k) (q.target_nonneg a d k) (q.target_gap_order ha hab d k)
  · intro b hb
    exact hm (q.target_nonneg b d k) (q.target_nonneg 0 d k) (q.target_gap_order le_rfl hb d k)
  · intro a b m ha hab hp hαp hH
    have hs := (calibrated_recall_target_order hB hν hα hχ H).2 hαp hH
    exact hs (q.target_nonneg b d _) (q.target_nonneg a d _) (q.target_gap_strict ha hab d m hp)

end PairProbe
end
end MindFormal.A716RecallConsumers
