import MindFormal.Example.AstraCarried.Primitives
import MindFormal.Tools.MeasurableReflectedODE
set_option linter.style.header false

/-! The full bank construction reuses the installed CoholdingCalendar proof,
with this independent family's primitive parameters and native run. -/


/-! Full II for an arbitrary continuous finite activity/trace calendar.
This coefficient is linear in the complete signed bank. Its global state
bound lets the existing fixed-mode solver construct every carried row at
once, including the ramps and gaps. No new solver is introduced. -/
namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {N : ℕ}

abbrev RelationBank (N : ℕ) := Fin N × Fin N → ℝ

def calendarRelation (P : Parameters) (x r U : ℝ → Fin N → ℝ)
    (t : ℝ) (W : RelationBank N) (ij : Fin N × Fin N) : ℝ :=
  (P.m : ℝ) * ((1 / 10) * r t ij.2 *
    (U t ij.1 - ∑ l, W (ij.1, l) * x t l) +
      (9 / 10) * x t ij.1 * (r t ij.2 - W ij))

theorem calendarRelation_continuous (P : Parameters)
    {x r U : ℝ → Fin N → ℝ} (hx : Continuous x) (hr : Continuous r)
    (hU : Continuous U) : Continuous (Function.uncurry (calendarRelation P x r U)) := by
  apply continuous_pi
  intro ij
  unfold Function.uncurry calendarRelation
  fun_prop

def calendarRelationL (N : ℕ) (P : Parameters) (X R : ℝ) : ℝ :=
  (P.m : ℝ) * ((1 / 10) * R * N * X + (9 / 10) * X)

theorem calendarRelationL_nonneg (N : ℕ) (P : Parameters) {X R : ℝ}
    (hX : 0 ≤ X) (hR : 0 ≤ R) : 0 ≤ calendarRelationL N P X R := by
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  unfold calendarRelationL
  positivity

/-- The full prediction sum is bounded in the bank's actual sup norm;
all diagonal and cross-group entries contribute. -/
theorem calendarPrediction_difference (x : Fin N → ℝ) {X : ℝ}
    (hx : ∀ l, |x l| ≤ X) (W Z : RelationBank N) (i : Fin N) :
    |(∑ l, W (i, l) * x l) - ∑ l, Z (i, l) * x l| ≤
      N * ‖W - Z‖ * X := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ l, |W (i, l) * x l - Z (i, l) * x l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, ‖W - Z‖ * X := by
      apply Finset.sum_le_sum
      intro l hl
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (norm_le_pi_norm (W - Z) (i, l)) (hx l)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Unlike a bounded-box comparison, this bank Lipschitz estimate is
global in W. It therefore constructs a carried bank without assuming
that the sought solution stays inside a chosen bank box. -/
theorem calendarRelation_lipschitz (P : Parameters) (x r U : ℝ → Fin N → ℝ)
    {t X R : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R)
    (hx : ∀ i, |x t i| ≤ X) (hr : ∀ i, |r t i| ≤ R) :
    LipschitzWith ⟨calendarRelationL N P X R, calendarRelationL_nonneg N P hX hR⟩
      (calendarRelation P x r U t) := by
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  apply LipschitzWith.of_dist_le_mul
  intro W Z
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg
    (calendarRelationL_nonneg N P hX hR) (norm_nonneg _))).mpr
  intro ij
  change |calendarRelation P x r U t W ij - calendarRelation P x r U t Z ij| ≤ _
  have hdiff : calendarRelation P x r U t W ij - calendarRelation P x r U t Z ij =
      -(P.m : ℝ) * ((1 / 10) * r t ij.2 *
        ((∑ l, W (ij.1, l) * x t l) - ∑ l, Z (ij.1, l) * x t l) +
          (9 / 10) * x t ij.1 * (W ij - Z ij)) := by
    unfold calendarRelation
    ring
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hm]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hm).trans
  have hp := calendarPrediction_difference (x t) hx W Z ij.1
  have hw : |W ij - Z ij| ≤ ‖W - Z‖ := norm_le_pi_norm (W - Z) ij
  have h₁ : |(1 / 10 : ℝ) * r t ij.2 *
      ((∑ l, W (ij.1, l) * x t l) - ∑ l, Z (ij.1, l) * x t l)| ≤
      (1 / 10) * R * (N * ‖W - Z‖ * X) := by
    rw [abs_mul, abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hr ij.2) (by norm_num)) hp
      (abs_nonneg _) (by positivity)
  have h₂ : |(9 / 10 : ℝ) * x t ij.1 * (W ij - Z ij)| ≤
      (9 / 10) * X * ‖W - Z‖ := by
    rw [abs_mul, abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx ij.1) (by norm_num)) hw
      (abs_nonneg _) (by positivity)
  calc
    _ ≤ (P.m : ℝ) * ((1 / 10) * R * (N * ‖W - Z‖ * X) +
        (9 / 10) * X * ‖W - Z‖) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hm
    _ = _ := by dsimp only [calendarRelationL]; ring

/-- A primitive finite zero-bank forcing bill for the same full II. -/
theorem calendarRelation_zero_bound (P : Parameters) (x r U : ℝ → Fin N → ℝ)
    {t X R Ub : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R) (hUb : 0 ≤ Ub)
    (hx : ∀ i, |x t i| ≤ X) (hr : ∀ i, |r t i| ≤ R)
    (hU : ∀ i, |U t i| ≤ Ub) :
    ‖calendarRelation P x r U t 0‖ ≤
      (P.m : ℝ) * R * ((1 / 10) * Ub + (9 / 10) * X) := by
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ij
  change |calendarRelation P x r U t 0 ij| ≤ _
  simp only [calendarRelation, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [show (P.m : ℝ) * ((1 / 10) * r t ij.2 * U t ij.1 +
      (9 / 10) * x t ij.1 * r t ij.2) =
        (P.m : ℝ) * r t ij.2 * ((1 / 10) * U t ij.1 + (9 / 10) * x t ij.1) by ring,
    abs_mul, abs_mul, abs_of_nonneg hm]
  apply mul_le_mul (mul_le_mul_of_nonneg_left (hr ij.2) hm) ?_ (abs_nonneg _) (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
    abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hU ij.1) (by norm_num))
    (mul_le_mul_of_nonneg_left (hx ij.1) (by norm_num))

end
end MindFormal.AstraCarried
