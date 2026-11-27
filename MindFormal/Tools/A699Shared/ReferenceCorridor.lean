import MindFormal.Tools.A699Shared.CenteredWindow
import MindFormal.Tools.ReflectedOU.Exponential
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory

/-- Deviation from the full deterministic moving-target convolution,
derived from the reflected equation and its original centered driver. -/
theorem scalar_reference_corridor {H ν b : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (x w : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (hT0 : ∀ s ∈ Icc 0 H, 0 ≤ T s)
    (hx : ScalarDynamics hH x w (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hb : 0 ≤ b) (t : HorizonTime H)
    (hw : ∀ s, s ≤ t → |w s - w ⟨0, le_rfl, hH⟩| ≤ b) :
    |x t - expConv ν (x ⟨0, le_rfl, hH⟩) T t| ≤ 2 * b := by
  obtain ⟨r, hr, hD⟩ := A641Awareness.reference_dynamics hH hν
    (hx.nonnegative ⟨0, le_rfl, hH⟩) T hT hT0
  have hh := A641Awareness.ordered_scalar_enclosure hH hν.le x r r w
    (fun s ↦ ν * (T s - x.IccExtend hH s))
    (fun s ↦ ν * (T s - expConv ν (x ⟨0, le_rfl, hH⟩) T s))
    (fun s ↦ ν * (T s - expConv ν (x ⟨0, le_rfl, hH⟩) T s)) T T T
    hx hD hD (fun s ↦ by simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val])
    (fun s ↦ by rw [hr]) (fun s ↦ by rw [hr])
    (by simp only [hr, expConv_zero, le_refl, and_self]) hb t
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hw
  rw [hr] at hh
  exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-- The raw-increment variance price is no larger than the printed
integrating-factor clock. Thus the fresh-increment estimate implies
SF11--SF13 with their stated constants. -/
theorem raw_variance_le_clock {ν G H : ℝ} (hν : 0 < ν) :
    G ^ 2 * H ≤ ReflectedOU.clock ν G H := by
  rw [ReflectedOU.clock, le_div_iff₀ (by positivity : 0 < 2 * ν)]
  have he := Real.add_one_le_exp (2 * ν * H)
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg G)]

theorem deviation_price_le_clock {ν G H d : ℝ}
    (hν : 0 < ν) (hG : 0 < G) (hH : 0 < H) :
    2 * Real.exp (-(d / 2) ^ 2 / (2 * G ^ 2 * H)) ≤
      2 * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G H)) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  have hV := ReflectedOU.clock_pos hν hG hH
  have he := raw_variance_le_clock (G := G) (H := H) hν
  have hd := div_le_div_of_nonneg_left (sq_nonneg d)
    (by positivity : 0 < 8 * G ^ 2 * H) (by nlinarith : 8 * G ^ 2 * H ≤
      8 * ReflectedOU.clock ν G H)
  have hf : -(d / 2) ^ 2 / (2 * G ^ 2 * H) = -(d ^ 2 / (8 * G ^ 2 * H)) := by ring
  rw [hf, neg_div]
  exact neg_le_neg hd

end
end MindFormal.A699Shared
