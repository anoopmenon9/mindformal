import MindFormal.Chapters.Ch07Concepts.CoholdingRampLag
import MindFormal.Chapters.Ch07Concepts.CoholdingScalarStability
set_option linter.style.header false

/-! Finite C5 preparation compared with the constant coholding row.
The ramp and D4 lag are charged by their actual integral areas. -/
namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {N : ℕ}

def plateauLoss (m β : ℝ) (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  m * ((1 - β) * ∑ j, a j ^ 2 + β * a i)

def plateauSource (m β : ℝ) (a U : Fin N → ℝ) (i : Fin N) : ℝ :=
  m * ((1 - β) * U i + β * a i)

theorem rampLoss_gap (m β lam t₀ : ℝ) (a : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    plateauLoss m β a i - rampLoss m β lam t₀ a i t =
      m * ((1 - β) * (∑ j, a j ^ 2) * (1 - ramp t₀ t * rampTrace lam t₀ t) +
        β * a i * (1 - ramp t₀ t)) := by
  unfold plateauLoss rampLoss
  ring

theorem rampSource_gap (m β lam t₀ : ℝ) (a U : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    plateauSource m β a U i - rampSource m β lam t₀ a U i t =
      m * ((1 - β) * U i * (1 - rampTrace lam t₀ t) +
        β * a i * (1 - ramp t₀ t * rampTrace lam t₀ t)) := by
  unfold plateauSource rampSource
  ring

theorem rampLoss_integral_gap {m β lam t₀ H : ℝ} {a : Fin N → ℝ} {i : Fin N}
    (hm : 0 ≤ m) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hai : 0 ≤ a i)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (hH : t₀ ≤ H) :
    (∫ t in (0 : ℝ)..H, |rampLoss m β lam t₀ a i t - plateauLoss m β a i|) ≤
      m * ((1 - β) * (∑ j, a j ^ 2) * (t₀ + 1 / lam) + β * a i * (t₀ / 2)) := by
  have hA : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)
  have hz : IntervalIntegrable (fun t ↦ 1 - ramp t₀ t) volume 0 H :=
    (continuous_const.sub (ramp_continuous t₀)).intervalIntegrable 0 H
  have hp : IntervalIntegrable (fun t ↦ 1 - ramp t₀ t * rampTrace lam t₀ t)
      volume 0 H := (continuous_const.sub ((ramp_continuous t₀).mul
        (rampTrace_continuous lam t₀))).intervalIntegrable 0 H
  have heq : (∫ t in (0 : ℝ)..H, |rampLoss m β lam t₀ a i t - plateauLoss m β a i|) =
      m * ((1 - β) * (∑ j, a j ^ 2) *
        (∫ t in (0 : ℝ)..H, 1 - ramp t₀ t * rampTrace lam t₀ t) +
          β * a i * (∫ t in (0 : ℝ)..H, 1 - ramp t₀ t)) := by
    have habs : (∫ t in (0 : ℝ)..H, |rampLoss m β lam t₀ a i t - plateauLoss m β a i|) =
        ∫ t in (0 : ℝ)..H, m * ((1 - β) * (∑ j, a j ^ 2) *
          (1 - ramp t₀ t * rampTrace lam t₀ t) + β * a i * (1 - ramp t₀ t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [uIcc_of_le (ht₀.le.trans hH)] at ht
      rw [abs_sub_comm, rampLoss_gap]
      apply abs_of_nonneg
      have hz₁ := (ramp_bounds ht₀ ht.1).2
      have hp₁ := (ramp_product_lag hlam ht₀ ht.1).1
      exact mul_nonneg hm (add_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ₁) hA) hp₁)
        (mul_nonneg (mul_nonneg hβ hai) (sub_nonneg.mpr hz₁)))
    rw [habs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hp.const_mul _) (hz.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [heq, ramp_integral_lag ht₀ hH]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (product_integral_lag_bound hlam ht₀ hH)
      (mul_nonneg (sub_nonneg.mpr hβ₁) hA)) le_rfl) hm

theorem rampSource_integral_gap {m β lam t₀ H : ℝ} {a U : Fin N → ℝ} {i : Fin N}
    (hm : 0 ≤ m) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hai : 0 ≤ a i) (hUi : 0 ≤ U i)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (hH : t₀ ≤ H) :
    (∫ t in (0 : ℝ)..H, |rampSource m β lam t₀ a U i t - plateauSource m β a U i|) ≤
      m * ((1 - β) * U i * (t₀ / 2 + 1 / lam) + β * a i * (t₀ + 1 / lam)) := by
  have hf : IntervalIntegrable (fun t ↦ 1 - rampTrace lam t₀ t) volume 0 H :=
    (continuous_const.sub (rampTrace_continuous lam t₀)).intervalIntegrable 0 H
  have hp : IntervalIntegrable (fun t ↦ 1 - ramp t₀ t * rampTrace lam t₀ t)
      volume 0 H := (continuous_const.sub ((ramp_continuous t₀).mul
        (rampTrace_continuous lam t₀))).intervalIntegrable 0 H
  have heq : (∫ t in (0 : ℝ)..H, |rampSource m β lam t₀ a U i t - plateauSource m β a U i|) =
      m * ((1 - β) * U i * (∫ t in (0 : ℝ)..H, 1 - rampTrace lam t₀ t) +
        β * a i * (∫ t in (0 : ℝ)..H, 1 - ramp t₀ t * rampTrace lam t₀ t)) := by
    have habs : (∫ t in (0 : ℝ)..H, |rampSource m β lam t₀ a U i t - plateauSource m β a U i|) =
        ∫ t in (0 : ℝ)..H, m * ((1 - β) * U i * (1 - rampTrace lam t₀ t) +
          β * a i * (1 - ramp t₀ t * rampTrace lam t₀ t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [uIcc_of_le (ht₀.le.trans hH)] at ht
      rw [abs_sub_comm, rampSource_gap]
      apply abs_of_nonneg
      exact mul_nonneg hm (add_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ₁) hUi)
          (sub_nonneg.mpr (rampTrace_bounds hlam ht₀ ht.1).2))
        (mul_nonneg (mul_nonneg hβ hai) (ramp_product_lag hlam ht₀ ht.1).1))
    rw [habs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hf.const_mul _) (hp.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [heq]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (trace_integral_lag_bound hlam ht₀ hH)
      (mul_nonneg (sub_nonneg.mpr hβ₁) hUi))
    (mul_le_mul_of_nonneg_left (product_integral_lag_bound hlam ht₀ hH)
      (mul_nonneg hβ hai))) hm

end
end MindFormal.ConceptPreparation
