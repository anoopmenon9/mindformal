/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.PairHistory

/-! Evaluated limits of the zero-start trace and the full mixed-link recurrence. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace PairCoefficients

def enteringLimit (p : PairCoefficients) (gap : ℝ) : ℝ :=
  p.x * (1 - p.pairDecay) * p.gapDecay gap / (1 - p.pairDecay * p.gapDecay gap)
def endingLimit (p : PairCoefficients) (gap : ℝ) : ℝ :=
  p.x * (1 - p.pairDecay) / (1 - p.pairDecay * p.gapDecay gap)
def GLimit (p : PairCoefficients) (gap : ℝ) : ℝ :=
  pairG p.lam p.pred p.bind p.x p.L (p.enteringLimit gap)
def JLimit (p : PairCoefficients) (gap : ℝ) : ℝ :=
  pairJ p.lam p.pred p.bind p.incoming p.x p.L (p.enteringLimit gap)
def WLimit (p : PairCoefficients) (gap : ℝ) : ℝ := p.JLimit gap / (1 - p.GLimit gap)

theorem cycle_pow_limit (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    Tendsto (fun k : ℕ ↦ (p.pairDecay * p.gapDecay gap) ^ k) atTop (𝓝 0) := by
  obtain ⟨hp0, hp1, hg0, hg1, hd⟩ := p.decay_bounds hg
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hp0.le hg0.le) (by linarith)

theorem entering_limit (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    Tendsto (p.entering gap) atTop (𝓝 (p.enteringLimit gap)) := by
  have h : Tendsto (fun k : ℕ ↦ p.x * (1 - p.pairDecay) * p.gapDecay gap *
      (1 - (p.pairDecay * p.gapDecay gap) ^ k) / (1 - p.pairDecay * p.gapDecay gap))
      atTop (𝓝 (p.x * (1 - p.pairDecay) * p.gapDecay gap * (1 - 0) /
        (1 - p.pairDecay * p.gapDecay gap))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub (p.cycle_pow_limit hg))).div_const _
  change Tendsto (fun k : ℕ ↦ p.x * (1 - p.pairDecay) * p.gapDecay gap *
    (1 - (p.pairDecay * p.gapDecay gap) ^ k) / (1 - p.pairDecay * p.gapDecay gap)) atTop _
  simpa only [enteringLimit, sub_zero, mul_one] using h

theorem ending_limit (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    Tendsto (p.ending gap) atTop (𝓝 (p.endingLimit gap)) := by
  have h : Tendsto (fun k : ℕ ↦ p.x * (1 - p.pairDecay) *
      (1 - (p.pairDecay * p.gapDecay gap) ^ k) / (1 - p.pairDecay * p.gapDecay gap))
      atTop (𝓝 (p.x * (1 - p.pairDecay) * (1 - 0) / (1 - p.pairDecay * p.gapDecay gap))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub (p.cycle_pow_limit hg))).div_const _
  change Tendsto (fun k : ℕ ↦ p.x * (1 - p.pairDecay) *
    (1 - (p.pairDecay * p.gapDecay gap) ^ k) / (1 - p.pairDecay * p.gapDecay gap)) atTop _
  simpa only [endingLimit, sub_zero, mul_one] using h

theorem enteringLimit_bounds (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    p.enteringLimit gap ∈ Icc 0 p.x :=
  isClosed_Icc.mem_of_tendsto (p.entering_limit hg)
    (Filter.Eventually.of_forall (p.entering_bounds hg))

theorem pairG_integral (p : PairCoefficients) (r : ℝ) :
    pairG p.lam p.pred p.bind p.x p.L r =
      Real.exp (-(∫ s in (0 : ℝ)..p.L, p.pred * p.trace r s + p.bind)) := by
  rw [show (∫ s in (0 : ℝ)..p.L, p.pred * p.trace r s + p.bind) =
    (p.pred * p.x + p.bind) * p.L + p.pred * (r - p.x) / p.lam *
      (1 - Real.exp (-p.lam * p.L)) from pair_exponent p.lam_pos.ne' p.L]
  unfold pairG
  congr 1
  ring

theorem pairG_bound (p : PairCoefficients) {r : ℝ} (hr : r ∈ Icc 0 p.x) :
    0 < pairG p.lam p.pred p.bind p.x p.L r ∧
      pairG p.lam p.pred p.bind p.x p.L r ≤ Real.exp (-p.bind * p.L) ∧
        Real.exp (-p.bind * p.L) < 1 := by
  refine ⟨Real.exp_pos _, ?_, Real.exp_lt_one_iff.mpr (by nlinarith [p.bind_pos, p.L_pos])⟩
  rw [p.pairG_integral]
  apply Real.exp_le_exp.mpr
  have h : (∫ s in (0 : ℝ)..p.L, p.bind) ≤
      ∫ s in (0 : ℝ)..p.L, p.pred * p.trace r s + p.bind := by
    apply intervalIntegral.integral_mono_on p.L_pos.le intervalIntegrable_const
      ((continuous_const.mul (p.trace_continuous r) |>.add continuous_const).intervalIntegrable _ _)
    intro s hs
    have := (p.trace_bounds hr hs.1).1
    simp only [Pi.add_apply, Pi.mul_apply]
    nlinarith [p.pred_pos]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  linarith

theorem continuous_pairG (p : PairCoefficients) :
    Continuous (pairG p.lam p.pred p.bind p.x p.L) := by unfold pairG; fun_prop

theorem continuous_pairPhi (p : PairCoefficients) :
    Continuous (pairPhi p.lam p.pred p.bind p.x p.L) := by
  have hc : Continuous (fun z : ℝ × ℝ ↦ Real.exp ((p.pred * p.x + p.bind) * z.2 +
      p.pred * (z.1 - p.x) / p.lam * (1 - Real.exp (-p.lam * z.2)))) := by fun_prop
  have h := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun r s : ℝ ↦ Real.exp ((p.pred * p.x + p.bind) * s +
      p.pred * (r - p.x) / p.lam * (1 - Real.exp (-p.lam * s))))
    hc (isCompact_Icc (a := 0) (b := p.L))
  have he : ∀ r, pairPhi p.lam p.pred p.bind p.x p.L r =
      ∫ s in Icc 0 p.L, Real.exp ((p.pred * p.x + p.bind) * s +
        p.pred * (r - p.x) / p.lam * (1 - Real.exp (-p.lam * s))) := by
    intro r
    rw [pairPhi, intervalIntegral.integral_of_le p.L_pos.le, integral_Icc_eq_integral_Ioc]
  simpa only [← he] using h

theorem continuous_pairJ (p : PairCoefficients) :
    Continuous (pairJ p.lam p.pred p.bind p.incoming p.x p.L) := by
  unfold pairJ
  exact continuous_const.mul ((continuous_const.sub p.continuous_pairG).sub
    ((continuous_const.mul p.continuous_pairG).mul p.continuous_pairPhi))

theorem W_limit (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    Tendsto (p.W gap) atTop (𝓝 (p.WLimit gap)) := by
  have hb : BddAbove (range (p.W gap)) := ⟨p.equilibrium, by
    rintro _ ⟨k, rfl⟩; exact (p.W_bounds hg k).2⟩
  have hw := tendsto_atTop_ciSup (p.W_count_order hg) hb
  have hG : Tendsto (p.G gap) atTop (𝓝 (p.GLimit gap)) :=
    p.continuous_pairG.continuousAt.tendsto.comp (p.entering_limit hg)
  have hJ : Tendsto (p.J gap) atTop (𝓝 (p.JLimit gap)) :=
    p.continuous_pairJ.continuousAt.tendsto.comp (p.entering_limit hg)
  have heq : (⨆ k, p.W gap k) = p.GLimit gap * (⨆ k, p.W gap k) + p.JLimit gap := by
    apply tendsto_nhds_unique (hw.comp (tendsto_add_atTop_nat 1))
    convert hG.mul hw |>.add hJ using 1
    ext k
    exact pairCompose_succ _ _ _
  have hG1 := (p.pairG_bound (p.enteringLimit_bounds hg)).2
  have hd : 1 - p.GLimit gap ≠ 0 := by dsimp [GLimit]; linarith
  have hval : (⨆ k, p.W gap k) = p.WLimit gap := by
    apply (eq_div_iff hd).mpr
    linarith
  rwa [hval] at hw

def minimalPairMass (p : PairCoefficients) : ℝ := p.x * (p.L - (1 - p.pairDecay) / p.lam)

theorem minimalPairMass_pos (p : PairCoefficients) : 0 < p.minimalPairMass := by
  apply mul_pos p.x_pos
  apply sub_pos.mpr
  apply (div_lt_iff₀ p.lam_pos).mpr
  have h := Real.add_one_lt_exp (show -p.lam * p.L ≠ 0 from
    mul_ne_zero (neg_ne_zero.mpr p.lam_pos.ne') p.L_pos.ne')
  change 1 - Real.exp (-p.lam * p.L) < p.L * p.lam
  linarith

theorem traceIntegral_sum (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) :
    p.traceIntegral gap k = ∑ j ∈ Finset.range k,
      (p.x * p.L + (p.entering gap j - p.x) * (1 - p.pairDecay) / p.lam) :=
  pairJr_eq_sum (p.decay_bounds hg).2.2.2.2.ne' k

theorem traceIntegral_lower (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) (k : ℕ) :
    (k : ℝ) * p.minimalPairMass ≤ p.traceIntegral gap k := by
  rw [p.traceIntegral_sum hg]
  have he : (k : ℝ) * p.minimalPairMass = ∑ _j ∈ Finset.range k, p.minimalPairMass := by simp
  rw [he]
  apply Finset.sum_le_sum
  intro j _
  have hr := (p.entering_bounds hg j).1
  have hp := (p.decay_bounds hg).2.1
  have hd : 0 ≤ (1 - p.pairDecay) / p.lam := div_nonneg (by linarith) p.lam_pos.le
  have := mul_nonneg hr hd
  dsimp [minimalPairMass]
  nlinarith [show (p.entering gap j - p.x) * (1 - p.pairDecay) / p.lam =
    (p.entering gap j - p.x) * ((1 - p.pairDecay) / p.lam) by ring]

theorem traceIntegral_count_order (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    Monotone (p.traceIntegral gap) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [p.traceIntegral_sum hg (k + 1), p.traceIntegral_sum hg k, Finset.sum_range_succ]
  have hr := (p.entering_bounds hg k).1
  have hp := (p.decay_bounds hg).2.1
  have hd : 0 ≤ (1 - p.pairDecay) / p.lam := div_nonneg (by linarith) p.lam_pos.le
  have := mul_nonneg hr hd
  have hm := p.minimalPairMass_pos
  dsimp [minimalPairMass] at hm
  nlinarith [show (p.entering gap k - p.x) * (1 - p.pairDecay) / p.lam =
    (p.entering gap k - p.x) * ((1 - p.pairDecay) / p.lam) by ring]

theorem traceIntegral_gap_order (p : PairCoefficients) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k : ℕ) : p.traceIntegral b k ≤ p.traceIntegral a k := by
  rw [p.traceIntegral_sum (ha.trans hab), p.traceIntegral_sum ha]
  apply Finset.sum_le_sum
  intro j _
  have hr := p.entering_gap_order ha hab j
  have hp := (p.decay_bounds ha).2.1
  have hl := p.lam_pos
  gcongr

theorem traceIntegral_limit (p : PairCoefficients) {gap : ℝ} (hg : 0 ≤ gap) :
    Tendsto (p.traceIntegral gap) atTop atTop :=
  tendsto_atTop_mono (p.traceIntegral_lower hg)
    (tendsto_natCast_atTop_atTop.atTop_mul_const p.minimalPairMass_pos)

end PairCoefficients
end
end MindFormal.A716RecallConsumers
