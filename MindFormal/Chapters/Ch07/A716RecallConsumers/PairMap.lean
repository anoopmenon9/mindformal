/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.LinearFlow
import MindFormal.Chapters.Ch07.PairingHistory

/-! The full mixed-write pair map, ordered on its invariant interval. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators

structure PairCoefficients where
  lam : ℝ
  pred : ℝ
  bind : ℝ
  incoming : ℝ
  x : ℝ
  L : ℝ
  lam_pos : 0 < lam
  pred_pos : 0 < pred
  bind_pos : 0 < bind
  incoming_pos : 0 < incoming
  x_pos : 0 < x
  L_pos : 0 < L

namespace PairCoefficients

def total (p : PairCoefficients) : ℝ := p.pred * p.x + p.bind
def equilibrium (p : PairCoefficients) : ℝ := p.incoming * p.x / p.total
def trace (p : PairCoefficients) (r t : ℝ) : ℝ :=
  p.x + (r - p.x) * Real.exp (-p.lam * t)
def flow (p : PairCoefficients) (r w : ℝ) : ℝ → ℝ :=
  linearFlow (fun t ↦ p.pred * p.trace r t + p.bind)
    (fun t ↦ p.incoming * p.trace r t) w

theorem total_pos (p : PairCoefficients) : 0 < p.total := by
  dsimp [total]; nlinarith [p.pred_pos, p.x_pos, p.bind_pos]

theorem equilibrium_pos (p : PairCoefficients) : 0 < p.equilibrium :=
  div_pos (mul_pos p.incoming_pos p.x_pos) p.total_pos

theorem trace_continuous (p : PairCoefficients) (r : ℝ) : Continuous (p.trace r) := by
  unfold trace; fun_prop

theorem trace_bounds (p : PairCoefficients) {r t : ℝ} (hr : r ∈ Icc 0 p.x) (ht : 0 ≤ t) :
    p.trace r t ∈ Icc 0 p.x := by
  have h0 := Real.exp_pos (-p.lam * t)
  have h1 : Real.exp (-p.lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.lam_pos])
  dsimp [trace]
  constructor <;> nlinarith [hr.1, hr.2]

theorem trace_order (p : PairCoefficients) {r s : ℝ} (h : r ≤ s) (t : ℝ) :
    p.trace r t ≤ p.trace s t := by
  dsimp [trace]; nlinarith [Real.exp_pos (-p.lam * t)]

theorem trace_strict (p : PairCoefficients) {r s : ℝ} (h : r < s) (t : ℝ) :
    p.trace r t < p.trace s t := by
  dsimp [trace]; nlinarith [Real.exp_pos (-p.lam * t)]

theorem flow_derivative (p : PairCoefficients) (r w t : ℝ) :
    HasDerivAt (p.flow r w)
      (p.incoming * p.trace r t - (p.pred * p.trace r t + p.bind) * p.flow r w t) t :=
  linearFlow_derivative (continuous_const.mul (p.trace_continuous r) |>.add continuous_const)
    (continuous_const.mul (p.trace_continuous r)) w t

theorem flow_continuous (p : PairCoefficients) (r w : ℝ) : Continuous (p.flow r w) :=
  continuous_iff_continuousAt.mpr fun t ↦ (p.flow_derivative r w t).continuousAt

@[simp] theorem flow_zero (p : PairCoefficients) (r w : ℝ) : p.flow r w 0 = w := by
  simp [flow]

theorem equilibrium_slope (p : PairCoefficients) :
    p.incoming - p.pred * p.equilibrium = p.incoming * p.bind / p.total := by
  unfold equilibrium
  field_simp [p.total_pos.ne']
  dsimp [total]
  ring

theorem flow_bounds (p : PairCoefficients) {r w t : ℝ}
    (hr : r ∈ Icc 0 p.x) (hw : w ∈ Icc 0 p.equilibrium) (ht : 0 ≤ t) :
    p.flow r w t ∈ Icc 0 p.equilibrium := by
  constructor
  · exact linearFlow_nonneg hw.1 ht fun s hs ↦
      mul_nonneg p.incoming_pos.le (p.trace_bounds hr hs.1).1
  · apply linearFlow_le_constant
      (continuous_const.mul (p.trace_continuous r) |>.add continuous_const)
      (continuous_const.mul (p.trace_continuous r)) hw.2 ht
    intro s hs
    have hb := p.trace_bounds hr hs.1
    have he := p.equilibrium_slope
    have hk : p.total * p.equilibrium = p.incoming * p.x := by
      dsimp [equilibrium]; field_simp [p.total_pos.ne']
    have hp := p.total_pos
    have hi := p.incoming_pos
    have hbi := p.bind_pos
    have hid : 0 < p.incoming * p.bind / p.total := div_pos (mul_pos hi hbi) hp
    have h := mul_nonneg (sub_nonneg.mpr hb.2) hid.le
    rw [← he] at h
    dsimp [total] at hk
    simp only [Pi.mul_apply, Pi.add_apply]
    nlinarith

theorem flow_initial_order (p : PairCoefficients) (r : ℝ) {u v : ℝ} (h : u ≤ v) (t : ℝ) :
    p.flow r u t ≤ p.flow r v t := linearFlow_initial_order _ _ h t

theorem flow_trace_order (p : PairCoefficients) {r s w t : ℝ}
    (hr : r ∈ Icc 0 p.x) (_hs : s ∈ Icc 0 p.x) (hrs : r ≤ s)
    (hw : w ∈ Icc 0 p.equilibrium) (ht : 0 ≤ t) : p.flow r w t ≤ p.flow s w t := by
  have hn : 0 ≤ p.flow s w t - p.flow r w t := by
    apply linear_nonneg_of_derivative
      (a := fun v ↦ p.pred * p.trace s v + p.bind)
      (f := fun v ↦ (p.incoming - p.pred * p.flow r w v) * (p.trace s v - p.trace r v))
      (continuous_const.mul (p.trace_continuous s) |>.add continuous_const) ht
      ((p.flow_continuous s w).sub (p.flow_continuous r w)).continuousOn
    · intro v hv
      convert (p.flow_derivative s w v).sub (p.flow_derivative r w v) using 1
      simp only [Pi.sub_apply]
      ring
    · simp
    · intro v hv
      apply mul_nonneg
      · have hb := (p.flow_bounds hr hw hv.1).2
        have he := p.equilibrium_slope
        have hp := div_pos (mul_pos p.incoming_pos p.bind_pos) p.total_pos
        nlinarith [p.pred_pos]
      · exact sub_nonneg.mpr (p.trace_order hrs v)
  linarith

theorem flow_evaluated (p : PairCoefficients) (r w : ℝ) :
    p.flow r w p.L = pairG p.lam p.pred p.bind p.x p.L r * w +
      pairJ p.lam p.pred p.bind p.incoming p.x p.L r := by
  exact pair_map p.lam_pos.ne' p.pred_pos.ne'

theorem pair_map_bounds (p : PairCoefficients) {r w : ℝ}
    (hr : r ∈ Icc 0 p.x) (hw : w ∈ Icc 0 p.equilibrium) :
    pairG p.lam p.pred p.bind p.x p.L r * w +
      pairJ p.lam p.pred p.bind p.incoming p.x p.L r ∈ Icc 0 p.equilibrium := by
  rw [← p.flow_evaluated]
  exact p.flow_bounds hr hw p.L_pos.le

theorem pair_map_trace_order (p : PairCoefficients) {r s w : ℝ}
    (hr : r ∈ Icc 0 p.x) (hs : s ∈ Icc 0 p.x) (hrs : r ≤ s)
    (hw : w ∈ Icc 0 p.equilibrium) :
    pairG p.lam p.pred p.bind p.x p.L r * w + pairJ p.lam p.pred p.bind p.incoming p.x p.L r ≤
      pairG p.lam p.pred p.bind p.x p.L s * w + pairJ p.lam p.pred p.bind p.incoming p.x p.L s := by
  simp_rw [← p.flow_evaluated]
  exact p.flow_trace_order hr hs hrs hw p.L_pos.le

end PairCoefficients
end
end MindFormal.A716RecallConsumers
