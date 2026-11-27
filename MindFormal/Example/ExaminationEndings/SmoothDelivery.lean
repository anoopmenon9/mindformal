import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option linter.style.header false
set_option linter.style.whitespace false

/-! EW1.4/EW1.8's equal-area smooth redistribution. These streams are
primitive input data; this module makes no assertion about native endings. -/
namespace MindFormal.ExaminationEndings
noncomputable section
open Set MeasureTheory

/-- A unit early bump, with a plateau on [1/10,9/10]. -/
def deliveryBump : ContDiffBump (1/2 : ℝ) :=
  ⟨2/5, 1/2, by norm_num, by norm_num⟩

def earlyDelivery (t : ℝ) : ℝ := 1/10 + (2/5) * deliveryBump t
def lateDelivery (t : ℝ) : ℝ := 1/10 + (2/5) * deliveryBump (t-1)

theorem delivery_bump_support : Function.support deliveryBump ⊆ Ioo (0 : ℝ) 1 := by
  rw [deliveryBump.support_eq]
  intro t ht
  change dist t (1/2:ℝ) < 1/2 at ht
  rw [Real.dist_eq, abs_lt] at ht
  constructor <;> linarith

theorem delivery_bump_plateau {t : ℝ} (ht : t ∈ Icc (1/10:ℝ) (9/10)) :
    deliveryBump t = 1 := by
  apply deliveryBump.one_of_mem_closedBall
  change dist t (1/2:ℝ) ≤ 2/5
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [ht.1, ht.2]

theorem delivery_bump_zero {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : deliveryBump t = 0 := by
  by_contra hn
  exact ht (delivery_bump_support hn)

theorem smooth_deliveries :
    ContDiff ℝ (⊤ : ℕ∞) earlyDelivery ∧ ContDiff ℝ (⊤ : ℕ∞) lateDelivery := by
  constructor
  · exact contDiff_const.add (contDiff_const.mul deliveryBump.contDiff)
  · exact contDiff_const.add (contDiff_const.mul
      (deliveryBump.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem delivery_bounds (t : ℝ) :
    earlyDelivery t ∈ Icc (1/10:ℝ) (1/2) ∧
    lateDelivery t ∈ Icc (1/10:ℝ) (1/2) := by
  have he0 : 0 ≤ deliveryBump t := deliveryBump.nonneg
  have he1 : deliveryBump t ≤ 1 := deliveryBump.le_one
  have hl0 : 0 ≤ deliveryBump (t-1) := deliveryBump.nonneg
  have hl1 : deliveryBump (t-1) ≤ 1 := deliveryBump.le_one
  dsimp [earlyDelivery, lateDelivery]
  constructor <;> constructor <;> linarith

/-- Exact area equality on the common horizon three. This is an
identity of the supplied streams, not a closeness conclusion. -/
theorem smooth_delivery_equal_area :
    (∫ t in (0:ℝ)..3, earlyDelivery t) = ∫ t in (0:ℝ)..3, lateDelivery t := by
  have he : (∫ t in (0:ℝ)..3, deliveryBump t) = ∫ t, deliveryBump t :=
    intervalIntegral.integral_eq_integral_of_support_subset fun t ht ↦
      ⟨(delivery_bump_support ht).1, (delivery_bump_support ht).2.le.trans (by norm_num)⟩
  have hl : (∫ t in (-1:ℝ)..2, deliveryBump t) = ∫ t, deliveryBump t :=
    intervalIntegral.integral_eq_integral_of_support_subset fun t ht ↦
      ⟨by linarith [(delivery_bump_support ht).1],
        (delivery_bump_support ht).2.le.trans (by norm_num)⟩
  have hi : IntervalIntegrable (fun t : ℝ ↦ deliveryBump t) volume 0 3 :=
    (deliveryBump.contDiff (n := (⊤ : ℕ∞))).continuous.intervalIntegrable 0 3
  have hj : IntervalIntegrable (fun t : ℝ ↦ deliveryBump (t-1)) volume 0 3 :=
    ((deliveryBump.contDiff (n := (⊤ : ℕ∞))).continuous.comp
      (continuous_id.sub continuous_const)).intervalIntegrable 0 3
  simp only [earlyDelivery, lateDelivery]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hj.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right]
  norm_num only [zero_sub, show (3:ℝ)-1=2 by norm_num]
  rw [he, hl]

/-- Adding one common integrable act consequence preserves the equality.
Application to actual histories still owes derivation of that common
consequence from their native records. -/
theorem smooth_delivery_equal_area_with_common_return (r : ℝ → ℝ)
    (hr : IntervalIntegrable r volume 0 3) :
    (∫ t in (0:ℝ)..3, earlyDelivery t+r t) =
      ∫ t in (0:ℝ)..3, lateDelivery t+r t := by
  rw [intervalIntegral.integral_add (smooth_deliveries.1.continuous.intervalIntegrable 0 3) hr,
    intervalIntegral.integral_add (smooth_deliveries.2.continuous.intervalIntegrable 0 3) hr,
    smooth_delivery_equal_area]

end
end MindFormal.ExaminationEndings
