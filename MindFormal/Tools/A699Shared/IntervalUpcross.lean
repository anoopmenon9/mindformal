import MindFormal.Tools.A699Shared.ScalarRecurrence
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A sufficiently large innovation increment on any subinterval forces an
upcrossing in that same interval. The target may depend on the complete path;
only its nonnegativity on the interval is used. This finite pathwise lemma
allows native consumers to use independent Brownian blocks without restarting
the state, its learning variables, its clocks, or its world. -/
theorem upcross_between {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (α : ℝ)
    (x w : C(HorizonTime H, ℝ)) (target : ℝ → ℝ)
    (hx : ScalarDynamics hH x w
      (fun s ↦ ν * (target s - x.IccExtend hH s)))
    (a b : HorizonTime H) (hab : a ≤ b)
    (htarget : ∀ t ∈ Icc a b, 0 ≤ target (t : ℝ))
    (hw : α * (1 + ν * ((b : ℝ) - a)) < w b - w a) :
    ∃ t ∈ Icc a b, α < x t := by
  by_contra h
  have hbelow : ∀ t ∈ Icc a b, x t ≤ α := by simpa using h
  obtain ⟨k, _, hkm, _, hke⟩ := hx.regulator
  have hk : 0 ≤ k b - k a := sub_nonneg.mpr (hkm hab)
  have hia := hx.integrable.mono_set (show uIcc 0 (a : ℝ) ⊆ uIcc 0 H by
    rw [uIcc_of_le a.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl a.property.2)
  have hiab := hx.integrable.mono_set
    (show uIcc (a : ℝ) b ⊆ uIcc 0 H by
      rw [uIcc_of_le (show (a : ℝ) ≤ b from hab), uIcc_of_le hH]
      exact Icc_subset_Icc a.property.1 b.property.2)
  have hi : -(ν : ℝ) * α * ((b : ℝ) - a) ≤
      ∫ s in (a : ℝ)..(b : ℝ), ν * (target s - x.IccExtend hH s) := by
    have hm := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := -(ν : ℝ) * α)) hiab (fun s hs ↦ ?_)
    · simpa only [intervalIntegral.integral_const, smul_eq_mul,
        mul_comm, mul_left_comm, mul_assoc] using hm
    · let t : HorizonTime H := ⟨s, a.property.1.trans hs.1, hs.2.trans b.property.2⟩
      have ht : t ∈ Icc a b := hs
      change -(ν : ℝ) * α ≤ ν * (target s - Set.IccExtend hH x t)
      rw [Set.IccExtend_val]
      have hb := hbelow t ht
      have hp := htarget t ht
      nlinarith [ν.coe_nonneg]
  have he := intervalIntegral.integral_add_adjacent_intervals hia hiab
  have ha := hke a
  have hb := hke b
  have h0 := hx.nonnegative a
  have h1 := hbelow b ⟨hab, le_rfl⟩
  nlinarith

end
end MindFormal.A699Shared
