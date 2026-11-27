import MindFormal.Tools.A640Standards.StakesRamp

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open A640Standards
open scoped NNReal ENNReal

/-- Infinite means that this positive initial affine margin never fails. -/
def affineRoot (a b : ℝ) : ℝ≥0∞ :=
  if b < 0 then ENNReal.ofReal (-a/b) else ⊤

/-- Both priority conventions have the same first - exit infimum, while
their boundary memberships remain different. -/
theorem affine_exit (a b : ℝ) (ha : 0 < a) (strict : Bool) :
    FirstExit.outward (fun z ↦
      if strict then 0 < a + b * (z : ℝ) else 0 ≤ a + b * (z : ℝ)) = affineRoot a b := by
  by_cases hb : b < 0
  · have hr : 0< -a/b := div_pos_of_neg_of_neg (neg_neg_of_pos ha) hb
    rw [affineRoot, ite_eq_left hb]
    have hc : ENNReal.ofReal (-a/b) = (↑(NNReal.mk (-a/b) hr.le) : ℝ≥0∞) := by
      rw [ENNReal.ofReal]
      congr 1
      exact Real.toNNReal_of_nonneg hr.le
    rw [hc]
    cases strict
    · exact StakesRamp.outward_root ha hb
    · apply FirstExit.cutoff_strict
      intro z _
      change 0 < a + b * (z : ℝ) ↔ (z : ℝ)< -a/b
      rw [lt_div_iff_of_neg hb]
      constructor <;> intro h <;> nlinarith
  · rw [affineRoot, ite_eq_right hb]
    apply FirstExit.no_failure
    intro z _
    have hp : 0 < a + b * (z : ℝ) :=
      add_pos_of_pos_of_nonneg ha (mul_nonneg (le_of_not_gt hb) z.property)
    cases strict
    · exact hp.le
    · exact hp

/-- All rivals and the deadline are simultaneous constraints. At a new
branch the coefficients, strict priority flags and entering margins are
recomputed; this theorem makes no continuation assumption across it. -/
theorem affine_family_exit {K : Type*} (a b : K → ℝ) (strict : K → Bool)
    (ha : ∀ k, 0 < a k) :
    FirstExit.outward (fun z ↦ ∀ k,
      if strict k then 0 < a k + b k * (z : ℝ) else 0 ≤ a k + b k * (z : ℝ))=
      ⨅ k, affineRoot (a k) (b k) := by
  rw [FirstExit.all_eq_inf]
  congr 1
  funext k
  exact affine_exit (a k) (b k) (ha k) (strict k)

end
end MindFormal.A654StandardsWhole
