import MindFormal.Equations.ComparisonLoad
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open scoped BigOperators

/-- M1: the reference pool sums every content, including jacket and background. -/
def pool {C : Type*} [Fintype C] (sigma : ℝ) (z : C → ℝ) : ℝ :=
  sigma + ∑ i, z i

/-- M2: the change is the sum of all changes, not just the focal price. -/
theorem pool_difference {C : Type*} [Fintype C] (sigma : ℝ) (zL zH : C → ℝ) :
    pool sigma zH - pool sigma zL = ∑ i, (zH i - zL i) := by
  simp only [pool, Finset.sum_sub_distrib]
  ring

/-- M2: swapping both original prices retains the jacket's finite difference. -/
theorem price_account (K S Q aL aH bL bH : ℝ) :
    (K + S + Q + aH + bL) - (K + S + Q + aL + bH) =
      aH - aL - (bH - bL) := by ring

/-- M2's affine encoding example; equal slopes give zero complete-pool change. -/
theorem affine_account (a b pL pH a0 b0 : ℝ) :
    (a * pH + a0) - (a * pL + a0) -
      ((b * pH + b0) - (b * pL + b0)) = (a - b) * (pH - pL) := by ring

/-- The primitive matched-family parameters in M2--M4. Positive targets are
required in both conditions; this data does not assert a winner or live event. -/
structure PoolParameters where
  (S Q g PL PH : ℝ)
  S_pos : 0 < S
  support_order : S < Q
  g_pos : 0 < g
  PL_pos : 0 < PL
  pool_order : PL < PH
  high_target_pos : 0 < S / PH - g

namespace PoolParameters
variable (p : PoolParameters)

def aGL : ℝ := p.S / p.PL - p.g
def aGH : ℝ := p.S / p.PH - p.g
def aNL : ℝ := p.Q / p.PL - p.g
def aNH : ℝ := p.Q / p.PH - p.g
def RL : ℝ := (p.S - p.g * p.PL) / (p.Q - p.g * p.PL)
def RH : ℝ := (p.S - p.g * p.PH) / (p.Q - p.g * p.PH)

theorem PH_pos : 0 < p.PH := p.PL_pos.trans p.pool_order

theorem numerator_high_pos : 0 < p.S - p.g * p.PH := by
  have h := (lt_div_iff₀ p.PH_pos).mp (sub_pos.mp p.high_target_pos)
  linarith

theorem denominator_high_pos : 0 < p.Q - p.g * p.PH := by
  linarith [p.numerator_high_pos, p.support_order]

theorem numerator_low_pos : 0 < p.S - p.g * p.PL := by
  nlinarith [p.numerator_high_pos, p.g_pos, p.pool_order]

theorem denominator_low_pos : 0 < p.Q - p.g * p.PL := by
  linarith [p.numerator_low_pos, p.support_order]

theorem targets_pos : 0 < p.aGL ∧ 0 < p.aGH ∧ 0 < p.aNL ∧ 0 < p.aNH := by
  have hl : p.g < p.S / p.PL := (lt_div_iff₀ p.PL_pos).mpr (by linarith [p.numerator_low_pos])
  have hnl : p.g < p.Q / p.PL := (lt_div_iff₀ p.PL_pos).mpr (by linarith [p.denominator_low_pos])
  have hnh : p.g < p.Q / p.PH := (lt_div_iff₀ p.PH_pos).mpr (by linarith [p.denominator_high_pos])
  exact ⟨sub_pos.mpr hl, p.high_target_pos, sub_pos.mpr hnl, sub_pos.mpr hnh⟩

theorem ratio_low : p.aGL / p.aNL = p.RL := by
  dsimp [aGL, aNL, RL]
  field_simp [p.PL_pos.ne', p.PH_pos.ne']

theorem ratio_high : p.aGH / p.aNH = p.RH := by
  dsimp [aGH, aNH, RH]
  field_simp [p.PL_pos.ne', p.PH_pos.ne']

theorem cutoff_difference : p.RL - p.RH =
    p.g * (p.Q - p.S) * (p.PH - p.PL) /
      ((p.Q - p.g * p.PL) * (p.Q - p.g * p.PH)) := by
  have hl := p.denominator_low_pos.ne'
  have hh := p.denominator_high_pos.ne'
  dsimp [RL, RH]
  field_simp
  ring

theorem cutoff_order : p.RH < p.RL := by
  have h : 0 < p.RL - p.RH := by
    rw [p.cutoff_difference]
    exact div_pos (mul_pos (mul_pos p.g_pos (sub_pos.mpr p.support_order))
      (sub_pos.mpr p.pool_order))
      (mul_pos p.denominator_low_pos p.denominator_high_pos)
  linarith

theorem cutoff_bounds : 0 < p.RH ∧ p.RH < p.RL ∧ p.RL < 1 := by
  refine ⟨div_pos p.numerator_high_pos p.denominator_high_pos, p.cutoff_order, ?_⟩
  change (p.S - p.g * p.PL) / (p.Q - p.g * p.PL) < 1
  exact (div_lt_one p.denominator_low_pos).mpr (by linarith [p.support_order])

theorem both_share_changes :
    p.aGL - p.aGH = p.S * (p.PH - p.PL) / (p.PL * p.PH) ∧
    p.aNL - p.aNH = p.Q * (p.PH - p.PL) / (p.PL * p.PH) := by
  dsimp [aGL, aGH, aNL, aNH]
  constructor <;> field_simp [p.PL_pos.ne', p.PH_pos.ne'] <;> ring

end PoolParameters

/-- M4 with changing support; increasing the focal price alone is insufficient. -/
theorem changing_support {PL PH : ℝ} (hL : PL ≠ 0) (hH : PH ≠ 0)
    (SL SH g : ℝ) :
    (SH / PH - g) - (SL / PL - g) =
      (PL * (SH - SL) - SL * (PH - PL)) / (PL * PH) := by
  field_simp [hL, hH]
  ring

/-- M7: an independently calibrated context value can offset or reverse crowding. -/
theorem context_margin (RL RH rL rH : ℝ) :
    (RL - rL) - (RH - rH) = (RL - RH) + (rH - rL) := by ring

/-- M6's algebraic cutoff; its money/value calibration is an additional premise. -/
theorem monetary_cutoff {hN : ℝ} (hh : 0 < hN) (cost benefit R : ℝ) :
    (hN + cost - benefit) / hN < R ↔ cost < benefit - hN * (1 - R) := by
  rw [div_lt_iff₀ hh]
  constructor <;> intro h <;> nlinarith

/-- M6: the cost-floor case has no reference yes; it does not force live error to zero. -/
theorem monetary_floor {cost benefit hN R : ℝ} (hh : 0 < hN)
    (hc : benefit ≤ cost) (hR : R < 1) :
    ¬ (hN + cost - benefit) / hN < R := by
  rw [monetary_cutoff hh]
  nlinarith [mul_pos hh (sub_pos.mpr hR)]

end
end MindFormal.MatchedSaving
