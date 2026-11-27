import MindFormal.Chapters.Ch08.A695LearningValue.BankLimit

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem selected_bank_rate {eta tau Kinf t : ℝ} (ht : 0 < tau) (ht0 : 0 ≤ t)
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 t)
    (veq : ∀ᵐ s, s ∈ Ioi (0 : ℝ) → HasDerivAt v
      ((eta * endogenousResidual tau v C D K s) • C s) s)
    (hi : IntegrableOn (endogenousWriterDefect eta tau Kinf v C D F K) (Ici 0)) :
    ‖v t - selectedBank eta tau Kinf v C D F K‖ ≤
      Real.exp (-(eta * ‖F‖ ^ 2 / tau) * t) *
        ‖bankParallel F (v 0 - endogenousCalibrated tau Kinf F)‖ +
      (∫ s in (0 : ℝ)..t, Real.exp (-(eta * ‖F‖ ^ 2 / tau) * (t - s)) *
        ‖endogenousWriterDefect eta tau Kinf v C D F K s‖) +
      ∫ s in Ioi t, ‖endogenousWriterDefect eta tau Kinf v C D F K s‖ := by
  let star := endogenousCalibrated tau Kinf F
  let eps := endogenousWriterDefect eta tau Kinf v C D F K
  let chi := eta * ‖F‖ ^ 2 / tau
  have hq : IntegrableOn (fun s ↦ bankPerpendicular F (eps s)) (Ioi 0) :=
    (bankPerpendicular F).integrable_comp (hi.mono_set Ioi_subset_Ici_self)
  have hqt := hq.mono_set (Ioi_subset_Ioi ht0)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hq hqt
  have hp := bank_parallel_identity ht ht0 v C D F hF K hv veq hi
  have hperp := bank_perpendicular_identity ht0 v C D F hF K hv veq hi
  have hdecomp : v t = star + bankParallel F (v t - star) + bankPerpendicular F (v t) := by
    rw [map_sub, bank_parallel_calibrated tau Kinf F hF]
    calc
      _ = bankParallel F (v t) + bankPerpendicular F (v t) :=
        (bank_decomposition F (v t)).symm
      _ = _ := by dsimp only [star]; abel
  have herror : v t - selectedBank eta tau Kinf v C D F K =
      Real.exp (-chi * t) • bankParallel F (v 0 - star) +
        (∫ s in (0 : ℝ)..t, Real.exp (-chi * (t - s)) • bankParallel F (eps s)) -
        ∫ s in Ioi t, bankPerpendicular F (eps s) := by
    rw [hdecomp]
    rw [show bankParallel F (v t - star) = _ from hp, hperp]
    dsimp only [selectedBank, star, eps, chi] at *
    rw [← hsplit]
    abel
  have hn : IntegrableOn (fun s ↦ ‖eps s‖) (Ici 0) := hi.norm
  have hni : IntervalIntegrable (fun s ↦ ‖eps s‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      (hn.mono_set Icc_subset_Ici_self)
  have hk : IntervalIntegrable (fun s ↦ Real.exp (-chi * (t - s)) * ‖eps s‖)
      volume 0 t := hni.continuousOn_mul (by fun_prop)
  have hpbound : ‖∫ s in (0 : ℝ)..t,
      Real.exp (-chi * (t - s)) • bankParallel F (eps s)‖ ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-chi * (t - s)) * ‖eps s‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht0 _ hk
    exact .of_forall fun s _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (bank_projection_bounds F hF (eps s)).1
        (Real.exp_pos _).le
  have hqbound : ‖∫ s in Ioi t, bankPerpendicular F (eps s)‖ ≤
      ∫ s in Ioi t, ‖eps s‖ := by
    apply MeasureTheory.norm_integral_le_of_norm_le
      (hn.mono_set (fun s hs ↦ ht0.trans hs.le))
    exact .of_forall fun s ↦ (bank_projection_bounds F hF (eps s)).2
  rw [herror]
  calc
    _ ≤ ‖Real.exp (-chi * t) • bankParallel F (v 0 - star)‖ +
        ‖∫ s in (0 : ℝ)..t, Real.exp (-chi * (t - s)) • bankParallel F (eps s)‖ +
        ‖∫ s in Ioi t, bankPerpendicular F (eps s)‖ := by
      have h1 := norm_sub_le
        (Real.exp (-chi * t) • bankParallel F (v 0 - star) +
          ∫ s in (0 : ℝ)..t, Real.exp (-chi * (t - s)) • bankParallel F (eps s))
        (∫ s in Ioi t, bankPerpendicular F (eps s))
      have h2 := norm_add_le (Real.exp (-chi * t) • bankParallel F (v 0 - star))
        (∫ s in (0 : ℝ)..t, Real.exp (-chi * (t - s)) • bankParallel F (eps s))
      linarith only [h1, h2]
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      dsimp only [chi, star, eps] at *
      linarith only [hpbound, hqbound]

end
end MindFormal.A695LearningValue
