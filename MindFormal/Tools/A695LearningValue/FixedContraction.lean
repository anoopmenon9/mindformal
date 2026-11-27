import MindFormal.Tools.ContractionEnclosure

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set

/-- A target map with Lipschitz constant q<1 gives decay at rate 1-q
for x'=target(x)-x. The negative logarithmic norm is derived, not supplied. -/
theorem fixed_target_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (target : E → E) (P : Set E) (center : E) (hc : target center = center)
    {q δ r a b : ℝ} (hab : a ≤ b) (hq1 : q < 1) (hδ : 0 ≤ δ) (hr : δ < r)
    (lip : ∀ z ∈ P, ‖target z - target center‖ ≤ q * ‖z - center‖)
    (x : ℝ → E) (hx : ContinuousOn x (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt x (target (x t) - x t) (Ici t) t)
    (hP : ∀ t ∈ Ico a b, x t ∈ P) (hstart : ‖x a - center‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖x t - center‖ ≤ δ * Real.exp ((q - 1) * (t - a)) := by
  have room : max δ (gronwallBound δ (q - 1) 0 (b - a)) < r := by
    rw [gronwallBound_of_K_ne_0 (sub_ne_zero.mpr hq1.ne)]
    simp only [zero_div, zero_mul, add_zero]
    have he : Real.exp ((q - 1) * (b - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hab))
    exact max_lt hr ((mul_le_of_le_one_right hδ he).trans_lt hr)
  have h := MindFormal.contraction_enclosure
    (v := fun _ z ↦ target z - z) (y := fun _ ↦ center) (y' := fun _ ↦ 0)
    (L := ContinuousLinearMap.id ℝ E) hx hd hP continuousOn_const
    (fun t _ ↦ (hasDerivAt_const t center).hasDerivWithinAt)
    (by intro t _; simp [hc]) (fun t _ z hz _ ↦ ?_) hstart room
  · intro t ht
    simpa [gronwallBound_of_K_ne_0 (sub_ne_zero.mpr hq1.ne)] using h t ht
  · refine ⟨1, by norm_num, fun h hh ↦ ?_⟩
    have he : z - center + h • (target z - z - (target center - center)) =
        (1 - h) • (z - center) + h • (target z - target center) := by module
    change ‖z - center + h • (target z - z - (target center - center))‖ ≤ _
    rw [he]
    calc
      _ ≤ ‖(1 - h) • (z - center)‖ + ‖h • (target z - target center)‖ := norm_add_le _ _
      _ = (1 - h) * ‖z - center‖ + h * ‖target z - target center‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hh.2]), abs_of_pos hh.1]
      _ ≤ (1 - h) * ‖z - center‖ + h * (q * ‖z - center‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (lip z hz) hh.1.le)
      _ = _ := by simp only [ContinuousLinearMap.id_apply]; ring

end
end MindFormal.A695LearningValue
