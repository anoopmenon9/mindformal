import MindFormal.Tools.Skorokhod
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section

theorem scale_max_zero {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    max (a * z) 0 = a * max z 0 := by
  rcases le_total 0 z with h | h
  · rw [max_eq_left h, max_eq_left (mul_nonneg ha h)]
  · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha h)]; ring

/-- Positive homogeneity transports the minimal normal regulator itself,
including every boundary contact, rather than only the interior equation. -/
theorem scaled_floor_regulator {H : ℝ} (f : C(HorizonTime H, ℝ))
    (a : ℝ) (ha : 0 ≤ a) (t : HorizonTime H) :
    floorRegulator (a • f) t = a * floorRegulator f t := by
  apply le_antisymm
  · apply floorRegulator_le _ t (mul_nonneg ha (floorReflection_nonnegative f t).1)
    intro s hs
    have h := mul_le_mul_of_nonneg_left
      ((le_max_left (-(f s)) 0).trans (floorRegulator_ge f s t hs)) ha
    simpa only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_neg] using h
  · obtain ⟨s,hs,he⟩ := floorRegulator_attained f t
    calc
      a * floorRegulator f t = max (-(a * f s)) 0 := by
        rw [he, ← scale_max_zero ha, mul_neg]
      _ ≤ floorRegulator (a • f) t := by
        simpa only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] using
          floorRegulator_ge (a • f) s t hs

theorem scaled_floor_reflection {H : ℝ} (f : C(HorizonTime H, ℝ))
    (a : ℝ) (ha : 0 ≤ a) (t : HorizonTime H) :
    floorReflection (a • f) t = a * floorReflection f t := by
  change a * f t + floorRegulator (a • f) t = a * (f t + floorRegulator f t)
  rw [scaled_floor_regulator f a ha]
  ring

end
end MindFormal.CompanionNoisePilot
