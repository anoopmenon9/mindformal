import MindFormal.Chapters.Ch07Concepts.CoholdingRampCalibration
import MindFormal.Chapters.Ch07Concepts.CoholdingConstantRow
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {N : ℕ}

/-- The two explicit finite-ramp bills, before multiplication by the
source-coordinate activity. Every term is charged from the actual C5 path. -/
def lossLagBill (m β lam t₀ : ℝ) (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  m * ((1 - β) * (∑ j, a j ^ 2) * (t₀ + 1 / lam) + β * a i * (t₀ / 2))

def sourceLagBill (m β lam t₀ : ℝ) (a U : Fin N → ℝ) (i : Fin N) : ℝ :=
  m * ((1 - β) * U i * (t₀ / 2 + 1 / lam) + β * a i * (t₀ + 1 / lam))

theorem ramp_scalar_plateau_error {m β lam t₀ H : ℝ} {a U : Fin N → ℝ} {i : Fin N}
    (hm : 0 ≤ m) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hai : 0 ≤ a i) (hUi : 0 ≤ U i)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (hH : t₀ ≤ H)
    (hγ : 0 < plateauLoss m β a i) :
    |rowScalar (rampLoss m β lam t₀ a i) (rampSource m β lam t₀ a U i) H -
      plateauSource m β a U i / plateauLoss m β a i *
        (1 - Real.exp (-plateauLoss m β a i * H))| ≤
      sourceLagBill m β lam t₀ a U i +
        plateauSource m β a U i / plateauLoss m β a i * lossLagBill m β lam t₀ a i := by
  have hF : 0 ≤ plateauSource m β a U i := mul_nonneg hm
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hβ₁) hUi) (mul_nonneg hβ hai))
  have hA : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)
  have hγ₀ : ∀ t ∈ Icc 0 H, 0 ≤ rampLoss m β lam t₀ a i t := by
    intro t ht
    exact mul_nonneg (mul_nonneg hm (ramp_bounds ht₀ ht.1).1)
      (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ₁) hA)
        (rampTrace_bounds hlam ht₀ ht.1).1) (mul_nonneg hβ hai))
  rw [← rowScalar_constant hγ.ne']
  have hs := rowScalar_stability (rampLoss_continuous m β lam t₀ a i)
    continuous_const (rampSource_continuous m β lam t₀ a U i) continuous_const
    (ht₀.le.trans hH) hγ₀
    (fun t ht ↦ rowScalar_constant_bound hγ hF ht.1)
  apply hs.trans
  exact add_le_add (rampSource_integral_gap hm hβ hβ₁ hai hUi hlam ht₀ hH)
    (mul_le_mul_of_nonneg_left (rampLoss_integral_gap hm hβ hβ₁ hai hlam ht₀ hH)
      (div_nonneg hF hγ.le))

/-- Coordinate-wise complete-row calibration. This keeps the diagonal
and every signed coordinate in the comparison, with no frozen writer. -/
theorem ramp_row_plateau_error {m β lam t₀ H : ℝ} {a U : Fin N → ℝ} {i : Fin N}
    (hm : 0 ≤ m) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hai : 0 ≤ a i) (hUi : 0 ≤ U i)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (hH : t₀ ≤ H)
    (hγ : 0 < plateauLoss m β a i) (j : Fin N) :
    |rampRow m β lam t₀ a U i H j - a j *
      (plateauSource m β a U i / plateauLoss m β a i *
        (1 - Real.exp (-plateauLoss m β a i * H)))| ≤
      |a j| * (sourceLagBill m β lam t₀ a U i +
        plateauSource m β a U i / plateauLoss m β a i * lossLagBill m β lam t₀ a i) := by
  rw [rampRow, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (ramp_scalar_plateau_error hm hβ hβ₁ hai hUi hlam ht₀ hH hγ) (abs_nonneg _)

end
end MindFormal.ConceptPreparation
