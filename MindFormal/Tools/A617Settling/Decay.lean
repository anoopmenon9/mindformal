import MindFormal.Tools.ScalarComparison
import Mathlib.Tactic
set_option linter.style.header false

/-! The deterministic upper comparison on each activity block. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory

def decayResponse (H start : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ 1 + (start - 1) * Real.exp (-(t : ℝ)), by fun_prop⟩

theorem decay_initial {H : ℝ} (hH : 0 ≤ H) (start : ℝ) :
    decayResponse H start ⟨0, le_rfl, hH⟩ = start := by simp [decayResponse]

theorem decay_nonneg {H start : ℝ} (hs : 0 ≤ start) (t : HorizonTime H) :
    0 ≤ decayResponse H start t := by
  have he := (Real.exp_pos (-(t : ℝ))).le
  have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property.1)
  have hp := mul_nonneg hs he
  change 0 ≤ 1 + (start - 1) * Real.exp (-(t : ℝ))
  nlinarith only [hp, he1]

theorem decay_dynamics {H start : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ start) :
    ScalarDynamics hH (decayResponse H start) 0
      (fun s ↦ 1 - (decayResponse H start).IccExtend hH s) := by
  have hi : IntervalIntegrable (fun s ↦ 1 - (decayResponse H start).IccExtend hH s)
      volume 0 H := (continuous_const.sub
        ((decayResponse H start).IccExtend hH).continuous).intervalIntegrable _ _
  refine ⟨hi, ⟨0, by simp, fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl, ?_⟩,
    decay_nonneg hs⟩
  intro t
  have hd (s : ℝ) : HasDerivAt (fun s ↦ 1 + (start - 1) * Real.exp (-s))
      (1 - (1 + (start - 1) * Real.exp (-s))) s := by
    convert (((hasDerivAt_id s).neg.exp.const_mul (start - 1)).const_add 1) using 1
    · ext u
      rfl
    · dsimp only [Pi.neg_apply, id_eq]
      ring
  have hci : IntervalIntegrable (fun s : ℝ ↦ 1 - (1 + (start - 1) * Real.exp (-s)))
      volume 0 (t : ℝ) := (by fun_prop :
        Continuous (fun s : ℝ ↦ 1 - (1 + (start - 1) * Real.exp (-s)))).intervalIntegrable _ _
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hci
  have he : (∫ s in (0 : ℝ)..(t : ℝ), 1 - (decayResponse H start).IccExtend hH s) =
      ∫ s in (0 : ℝ)..(t : ℝ), 1 - (1 + (start - 1) * Real.exp (-s)) := by
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le t.property.1] at hs'
    have hv := Set.IccExtend_val hH (decayResponse H start)
      ⟨s, hs'.1, hs'.2.trans t.property.2⟩
    change (decayResponse H start).IccExtend hH s =
      1 + (start - 1) * Real.exp (-s) at hv
    dsimp only
    rw [hv]
  rw [he, decay_initial hH]
  simp only [neg_zero, Real.exp_zero, mul_one] at hf
  simp only [decayResponse, ContinuousMap.coe_mk, ContinuousMap.zero_apply,
    sub_self, add_zero]
  linarith only [hf]

end
end MindFormal.A617Settling
