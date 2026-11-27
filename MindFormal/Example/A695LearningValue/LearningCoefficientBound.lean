import MindFormal.Example.A695LearningValue.LearningMass

set_option linter.style.header false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried.Omission

variable {N : ℕ}

theorem coefficient_nonnegative (P : Parameters) (D : Display N) {t : ℝ}
    (ht : 0 ≤ t) (i j : Fin N) : 0 ≤ coefficient P D i j t := by
  apply intervalIntegral.integral_nonneg ht
  intro u hu
  exact mul_nonneg (base_bounds D j hu.1).2.1
    (add_nonneg (mul_nonneg (by linarith [P.β_lt_one]) (D.bounds u i).1)
      (mul_nonneg P.β_pos.le (base_bounds D i hu.1).1.1))

theorem coefficient_input_mass (P : Parameters) (D : Display N) {t : ℝ}
    (ht : 0 ≤ t) (i j : Fin N) :
    coefficient P D i j t ≤ ∫ u in (0 : ℝ)..t, D.input u j := by
  have hr : IntervalIntegrable (baseR D j) volume 0 t :=
    (baseR_continuousOn D j ht).intervalIntegrable_of_Icc ht
  have hc := intervalIntegral.integral_mono_on (μ := volume) ht
    (coefficient_integrable P D i j ht) hr (by
      intro u hu
      have h1 := mul_le_mul_of_nonneg_left (D.bounds u i).2
        (by linarith [P.β_lt_one] : 0 ≤ 1-P.β)
      have h2 := mul_le_mul_of_nonneg_left (base_bounds D i hu.1).1.2 P.β_pos.le
      have hb : (1-P.β)*D.input u i+P.β*baseX D i u ≤ 1 := by linarith
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hb (base_bounds D j hu.1).2.1)
  have hT := intervalIntegral.integral_mono_on (μ := volume) ht
    (baseTarget_integrable D j 0 t) (input_integrable D j 0 t) (by
      intro u _
      have hp : 1 ≤ pool 1 (D.input u) := by
        unfold pool
        linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) ↦ (D.bounds u k).1)]
      change max (D.input u j/pool 1 (D.input u)-0) 0 ≤ D.input u j
      simp only [sub_zero]
      exact max_le (div_le_self (D.bounds u j).1 hp) (D.bounds u j).1)
  exact hc.trans ((base_mass D ht j).trans hT)

theorem coefficient_prefix_input_mass (P : Parameters) (D : Display N) {t H : ℝ}
    (ht : t ∈ Icc (0 : ℝ) H) (i j : Fin N) :
    coefficient P D i j t ≤ ∫ u in (0 : ℝ)..H, D.input u j := by
  apply (coefficient_input_mass P D ht.1 i j).trans
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (.of_forall fun u ↦ (D.bounds u j).1) (input_integrable D j 0 H)

/-- The accumulated leading coefficient is bounded by the presentation
time, uniformly over the length of a subsequent blank. -/
theorem coefficient_mass_bound (P : Parameters) (D : Display N) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hu : ∀ u ∈ Ioc a t, D.input u = 0)
    (i j : Fin N) : coefficient P D i j t ≤ a := by
  have ht := ha.trans hat
  have hr : IntervalIntegrable (baseR D j) volume 0 t :=
    (baseR_continuousOn D j ht).intervalIntegrable_of_Icc ht
  have hb := intervalIntegral.integral_mono_on (μ := volume) ht
    (coefficient_integrable P D i j ht) hr (by
      intro u hu'
      have hc : (1-P.β)*D.input u i+P.β*baseX D i u ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left (D.bounds u i).2
          (by linarith [P.β_lt_one] : 0 ≤ 1-P.β)
        have h2 := mul_le_mul_of_nonneg_left (base_bounds D i hu'.1).1.2 P.β_pos.le
        linarith
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hc (base_bounds D j hu'.1).2.1)
  exact hb.trans ((base_mass D ht j).trans (baseTarget_mass D ha hat hu j))

end
end MindFormal.A695LearningValue.LearningLeading
