/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.PairMap
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The carried zero-start trace and the evaluated full mixed-link history. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace PairCoefficients

def pairDecay (p : PairCoefficients) : ℝ := Real.exp (-p.lam * p.L)
def gapDecay (p : PairCoefficients) (gap : ℝ) : ℝ := Real.exp (-p.lam * gap)
def entering (p : PairCoefficients) (gap : ℝ) (k : ℕ) : ℝ :=
  pairRin p.x p.pairDecay (p.gapDecay gap) k
def ending (p : PairCoefficients) (gap : ℝ) (k : ℕ) : ℝ :=
  pairRtest p.x p.pairDecay (p.gapDecay gap) k
def G (p : PairCoefficients) (gap : ℝ) (k : ℕ) : ℝ :=
  pairG p.lam p.pred p.bind p.x p.L (p.entering gap k)
def J (p : PairCoefficients) (gap : ℝ) (k : ℕ) : ℝ :=
  pairJ p.lam p.pred p.bind p.incoming p.x p.L (p.entering gap k)
def W (p : PairCoefficients) (gap : ℝ) (k : ℕ) : ℝ := pairCompose (p.G gap) (p.J gap) k
def traceIntegral (p : PairCoefficients) (gap : ℝ) (k : ℕ) : ℝ :=
  pairJr p.x p.pairDecay (p.gapDecay gap) p.lam p.L k

theorem decay_bounds (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    0 < p.pairDecay ∧ p.pairDecay < 1 ∧ 0 < p.gapDecay gap ∧ p.gapDecay gap ≤ 1 ∧
      0 < 1 - p.pairDecay * p.gapDecay gap := by
  have hp0 : 0 < p.pairDecay := Real.exp_pos (-p.lam * p.L)
  have hp1 : p.pairDecay < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [p.lam_pos, p.L_pos])
  have hg0 : 0 < p.gapDecay gap := Real.exp_pos (-p.lam * gap)
  have hg1 : p.gapDecay gap ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.lam_pos])
  refine ⟨hp0, hp1, hg0, hg1, ?_⟩
  have := mul_le_mul_of_nonneg_left hg1 hp0.le
  nlinarith

@[simp] theorem entering_zero (p : PairCoefficients) (gap : ℝ) : p.entering gap 0 = 0 :=
  pairRin_zero _ _ _

theorem entering_succ (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) :
    p.entering gap (k + 1) =
      (p.x * (1 - p.pairDecay) + p.entering gap k * p.pairDecay) * p.gapDecay gap := by
  have hd := (p.decay_bounds hg).2.2.2.2.ne'
  rw [entering, pairRin_succ hd, pairRend_eq hd]
  simp only [entering]
  ring

theorem entering_bounds (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) :
    p.entering gap k ∈ Icc 0 p.x := by
  obtain ⟨hp0, hp1, hg0, hg1, hd⟩ := p.decay_bounds hg
  induction k with
  | zero => simpa using p.x_pos.le
  | succ k ih =>
    rw [p.entering_succ hg]
    have hx := p.x_pos
    have hpg : 0 ≤ 1 - p.pairDecay := by linarith
    have ha : 0 ≤ p.x * (1 - p.pairDecay) + p.entering gap k * p.pairDecay := by
      exact add_nonneg (mul_nonneg hx.le hpg) (mul_nonneg ih.1 hp0.le)
    constructor
    · positivity
    · have hA : p.x * (1 - p.pairDecay) + p.entering gap k * p.pairDecay ≤ p.x := by
        nlinarith [ih.2]
      exact (mul_le_mul_of_nonneg_left hg1 ha).trans (by simpa using hA)

theorem entering_count_order (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    Monotone (p.entering gap) := by
  obtain ⟨hp0, hp1, hg0, hg1, hd⟩ := p.decay_bounds hg
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => simpa using (p.entering_bounds hg 1).1
  | succ k ih =>
    calc
      p.entering gap (k + 1) =
        (p.x * (1 - p.pairDecay) + p.entering gap k * p.pairDecay) * p.gapDecay gap :=
          p.entering_succ hg k
      _ ≤ (p.x * (1 - p.pairDecay) + p.entering gap (k + 1) * p.pairDecay) * p.gapDecay gap := by
        gcongr
      _ = p.entering gap (k + 1 + 1) := (p.entering_succ hg (k + 1)).symm

theorem entering_gap_order (p : PairCoefficients) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k : ℕ) : p.entering b k ≤ p.entering a k := by
  have hb : 0 ≤ b := ha.trans hab
  have hdec : p.gapDecay b ≤ p.gapDecay a := Real.exp_le_exp.mpr (by nlinarith [p.lam_pos])
  obtain ⟨hp0, hp1, hga0, hga1, hd⟩ := p.decay_bounds ha
  have hgb0 := (p.decay_bounds hb).2.2.1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [p.entering_succ hb, p.entering_succ ha]
    have ha0 := (p.entering_bounds ha k).1
    have hb0 := (p.entering_bounds hb k).1
    have hx := p.x_pos
    have hpg : 0 ≤ 1 - p.pairDecay := by linarith
    gcongr

@[simp] theorem ending_zero (p : PairCoefficients) (gap : ℝ) : p.ending gap 0 = 0 := by
  simp [ending, pairRtest]

theorem ending_succ (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) :
    p.ending gap (k + 1) = p.x * (1 - p.pairDecay) + p.entering gap k * p.pairDecay := by
  have hd := (p.decay_bounds hg).2.2.2.2.ne'
  change pairRend p.x p.pairDecay (p.gapDecay gap) k = _
  rw [pairRend_eq hd]
  dsimp [entering]
  ring

theorem ending_nonneg (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) :
    0 ≤ p.ending gap k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [p.ending_succ hg]
    obtain ⟨hp0, hp1, _⟩ := p.decay_bounds hg
    have := (p.entering_bounds hg k).1
    have hx := p.x_pos
    have hpg : 0 ≤ 1 - p.pairDecay := by linarith
    positivity

theorem ending_count_order (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    Monotone (p.ending gap) := by
  apply monotone_nat_of_le_succ
  intro k
  cases k with
  | zero => simpa using p.ending_nonneg hg 1
  | succ k =>
    rw [p.ending_succ hg (k + 1), p.ending_succ hg k]
    have h := p.entering_count_order hg (Nat.le_succ k)
    have := (p.decay_bounds hg).1
    gcongr

theorem ending_gap_order (p : PairCoefficients) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k : ℕ) : p.ending b k ≤ p.ending a k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [p.ending_succ (ha.trans hab), p.ending_succ ha]
    have := p.entering_gap_order ha hab k
    have := (p.decay_bounds ha).1
    gcongr

@[simp] theorem W_zero (p : PairCoefficients) (gap : ℝ) : p.W gap 0 = 0 := pairCompose_zero _ _

theorem W_succ (p : PairCoefficients) (gap : ℝ) (k : ℕ) :
    p.W gap (k + 1) = p.flow (p.entering gap k) (p.W gap k) p.L := by
  rw [p.flow_evaluated]
  exact pairCompose_succ _ _ _

theorem W_bounds (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) :
    p.W gap k ∈ Icc 0 p.equilibrium := by
  induction k with
  | zero => simpa using p.equilibrium_pos.le
  | succ k ih => rw [p.W_succ]; exact p.flow_bounds (p.entering_bounds hg k) ih p.L_pos.le

theorem W_count_order (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) : Monotone (p.W gap) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => simpa using (p.W_bounds hg 1).1
  | succ k ih =>
    calc
      p.W gap (k + 1) = p.flow (p.entering gap k) (p.W gap k) p.L := p.W_succ gap k
      _ ≤ p.flow (p.entering gap k) (p.W gap (k + 1)) p.L := p.flow_initial_order _ ih _
      _ ≤ p.flow (p.entering gap (k + 1)) (p.W gap (k + 1)) p.L :=
        p.flow_trace_order (p.entering_bounds hg k) (p.entering_bounds hg (k + 1))
          (p.entering_count_order hg (Nat.le_succ k)) (p.W_bounds hg (k + 1)) p.L_pos.le
      _ = p.W gap (k + 1 + 1) := (p.W_succ gap (k + 1)).symm

theorem W_gap_order (p : PairCoefficients) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k : ℕ) : p.W b k ≤ p.W a k := by
  have hb := ha.trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [p.W_succ b, p.W_succ a]
    exact (p.flow_initial_order _ ih _).trans (p.flow_trace_order (p.entering_bounds hb k)
      (p.entering_bounds ha k) (p.entering_gap_order ha hab k) (p.W_bounds ha k) p.L_pos.le)

end PairCoefficients
end
end MindFormal.A716RecallConsumers
