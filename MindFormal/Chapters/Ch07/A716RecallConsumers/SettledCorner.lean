/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.PairPool

/-! The separately initialized, settled-trace massed corner. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace PairCoefficients

theorem settled_J (p : PairCoefficients) :
    pairJ p.lam p.pred p.bind p.incoming p.x p.L p.x =
      p.equilibrium * (1 - Real.exp (-p.total * p.L)) := by
  have hphi : pairPhi p.lam p.pred p.bind p.x p.L p.x =
      (Real.exp (p.total * p.L) - 1) / p.total := by
    simp only [pairPhi, sub_self, mul_zero, zero_div, zero_mul, add_zero]
    rw [integral_exp_mul_eq_expQuotient]
    change expQuotient p.total p.L = _
    simp [expQuotient, p.total_pos.ne']
  have hG : pairG p.lam p.pred p.bind p.x p.L p.x = Real.exp (-p.total * p.L) := by
    simp [pairG, total]
  have he : Real.exp (-p.total * p.L) * Real.exp (p.total * p.L) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [pairJ, hG, hphi, equilibrium]
  field_simp [p.total_pos.ne', p.pred_pos.ne']
  dsimp [total] at *
  simp only [neg_mul] at *
  linear_combination -p.incoming * p.bind * he

def settledWeight (p : PairCoefficients) (k : ℕ) : ℝ :=
  pairCompose (fun _ ↦ pairG p.lam p.pred p.bind p.x p.L p.x)
    (fun _ ↦ pairJ p.lam p.pred p.bind p.incoming p.x p.L p.x) k

theorem settled_exponential (p : PairCoefficients) (k : ℕ) :
    p.settledWeight k = p.equilibrium * (1 - Real.exp (-p.total * (k : ℝ) * p.L)) := by
  have hG : pairG p.lam p.pred p.bind p.x p.L p.x = Real.exp (-p.total * p.L) := by
    simp [pairG, total]
  induction k with
  | zero => simp [settledWeight, pairCompose_zero]
  | succ k ih =>
    change pairCompose _ _ (k + 1) = _
    rw [pairCompose_succ, ← settledWeight, ih, p.settled_J, hG]
    have he : Real.exp (-p.total * ((k + 1 : ℕ) : ℝ) * p.L) =
        Real.exp (-p.total * p.L) * Real.exp (-p.total * (k : ℝ) * p.L) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    ring

end PairCoefficients
end
end MindFormal.A716RecallConsumers
