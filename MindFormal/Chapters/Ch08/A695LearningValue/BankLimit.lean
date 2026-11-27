import MindFormal.Chapters.Ch08.A695LearningValue.BankProjection

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem bank_parallel_identity {eta tau Kinf H : ℝ} (ht : 0 < tau) (hH : 0 ≤ H)
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt v
      ((eta * endogenousResidual tau v C D K t) • C t) t)
    (hi : IntegrableOn (endogenousWriterDefect eta tau Kinf v C D F K) (Ici 0)) :
    bankParallel F (v H - endogenousCalibrated tau Kinf F) =
      Real.exp (-(eta * ‖F‖ ^ 2 / tau) * H) •
        bankParallel F (v 0 - endogenousCalibrated tau Kinf F) +
      ∫ s in (0 : ℝ)..H, Real.exp (-(eta * ‖F‖ ^ 2 / tau) * (H - s)) •
        bankParallel F (endogenousWriterDefect eta tau Kinf v C D F K s) := by
  let star := endogenousCalibrated tau Kinf F
  let e := fun t ↦ bankParallel F (v t - star)
  have hac := (bankParallel F).lipschitzWith.comp_absolutelyContinuousOnInterval
    (hv.fun_sub (LipschitzWith.const star).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hfi : IntegrableOn (fun t ↦ bankParallel F
      (endogenousWriterDefect eta tau Kinf v C D F K t)) (Ici 0) :=
    (bankParallel F).integrable_comp hi
  apply ac_constant_decay hH (eta * ‖F‖ ^ 2 / tau) e _ hac
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr
      (hfi.mono_set Icc_subset_Ici_self))
  filter_upwards [veq] with t hdt hti
  have hd := (bankParallel F).hasFDerivAt.comp_hasDerivAt t
    ((hdt hti.1).sub_const star)
  change HasDerivAt e (bankParallel F
    ((eta * endogenousResidual tau v C D K t) • C t)) t at hd
  rw [bank_parallel_ode eta tau Kinf v C D F hF ht.ne' K t] at hd
  exact hd

theorem bank_perpendicular_identity {eta tau Kinf H : ℝ} (hH : 0 ≤ H)
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt v
      ((eta * endogenousResidual tau v C D K t) • C t) t)
    (hi : IntegrableOn (endogenousWriterDefect eta tau Kinf v C D F K) (Ici 0)) :
    bankPerpendicular F (v H) = bankPerpendicular F (v 0) +
      ∫ s in (0 : ℝ)..H,
        bankPerpendicular F (endogenousWriterDefect eta tau Kinf v C D F K s) := by
  have hac := (bankPerpendicular F).lipschitzWith.comp_absolutelyContinuousOnInterval hv
  have hfi : IntegrableOn (fun t ↦ bankPerpendicular F
      (endogenousWriterDefect eta tau Kinf v C D F K t)) (Ici 0) :=
    (bankPerpendicular F).integrable_comp hi
  have hd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) H → HasDerivAt
      (fun s ↦ bankPerpendicular F (v s))
      (bankPerpendicular F (endogenousWriterDefect eta tau Kinf v C D F K t)) t := by
    filter_upwards [veq] with t hdt hti
    have hd := (bankPerpendicular F).hasFDerivAt.comp_hasDerivAt t (hdt hti.1)
    simpa only [Function.comp_def, endogenousWriterDefect, map_sub, map_smul,
      bank_perpendicular_self F hF, smul_zero, sub_zero, endogenousResidual] using hd
  have he := ac_integral_identity hH _ _ hac
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr
      (hfi.mono_set Icc_subset_Ici_self)) hd
  simpa only [Function.comp_def, add_comm] using sub_eq_iff_eq_add.mp he

def selectedBank (eta tau Kinf : ℝ) (v C D : ℝ → E) (F : E) (K : ℝ → ℝ) : E :=
  endogenousCalibrated tau Kinf F + bankPerpendicular F (v 0) +
    ∫ s in Ioi (0 : ℝ),
      bankPerpendicular F (endogenousWriterDefect eta tau Kinf v C D F K s)

omit [CompleteSpace E] in
theorem selected_bank_formula {eta tau Kinf : ℝ}
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ) :
    selectedBank eta tau Kinf v C D F K =
      endogenousCalibrated tau Kinf F + bankPerpendicular F (v 0) +
        eta • ∫ s in Ioi (0 : ℝ), endogenousResidual tau v C D K s •
          bankPerpendicular F (C s - F) := by
  unfold selectedBank
  simp_rw [bank_perpendicular_ode eta tau Kinf v C D F hF K,
    mul_smul]
  rw [integral_smul]

/-- The full vector limit from the integrable complete defect; neither
boundedness of the bank nor forcing integrability is presumed in the
source-level assembly below. -/
theorem selected_bank_limit {eta tau Kinf : ℝ} (he : 0 < eta) (ht : 0 < tau)
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hv : ∀ H : ℝ, 0 ≤ H → AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt v
      ((eta * endogenousResidual tau v C D K t) • C t) t)
    (hi : IntegrableOn (endogenousWriterDefect eta tau Kinf v C D F K) (Ici 0)) :
    Tendsto v atTop (𝓝 (selectedBank eta tau Kinf v C D F K)) := by
  let star := endogenousCalibrated tau Kinf F
  let ep := fun t ↦ bankParallel F (v t - star)
  let eq := fun t ↦ bankPerpendicular F (v t)
  let fp := fun t ↦ bankParallel F (endogenousWriterDefect eta tau Kinf v C D F K t)
  let fq := fun t ↦ bankPerpendicular F (endogenousWriterDefect eta tau Kinf v C D F K t)
  have hfp : IntegrableOn fp (Ici 0) := (bankParallel F).integrable_comp hi
  have hfq : IntegrableOn fq (Ici 0) := (bankPerpendicular F).integrable_comp hi
  have hc : 0 < eta * ‖F‖ ^ 2 / tau := by positivity
  have hp : Tendsto ep atTop (𝓝 0) := by
    apply (endogenous_stable_component_tendsto hc (ep 0) fp hfp).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
    exact (bank_parallel_identity ht ht0 v C D F hF K (hv t ht0) veq hi).symm
  have hq : Tendsto eq atTop (𝓝 (eq 0 + ∫ s in Ioi (0 : ℝ), fq s)) := by
    apply ((intervalIntegral_tendsto_integral_Ioi 0
      (hfq.mono_set Ioi_subset_Ici_self) tendsto_id).const_add (eq 0)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
    exact (bank_perpendicular_identity ht0 v C D F hF K (hv t ht0) veq hi).symm
  have hd (t : ℝ) : v t = star + ep t + eq t := by
    dsimp [ep, eq]
    rw [map_sub, bank_parallel_calibrated tau Kinf F hF]
    calc
      _ = bankParallel F (v t) + bankPerpendicular F (v t) := (bank_decomposition F (v t)).symm
      _ = _ := by abel
  have hl := (hp.const_add star).add hq
  simp only [add_zero] at hl
  have hl' : Tendsto (fun t ↦ star + ep t + eq t) atTop
      (𝓝 (selectedBank eta tau Kinf v C D F K)) := by
    simpa only [selectedBank, star, eq, fq, add_assoc] using hl
  apply hl'.congr'
  exact .of_forall fun t ↦ (hd t).symm

theorem selected_bank_calibration {eta tau Kinf : ℝ}
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hi : IntegrableOn (endogenousWriterDefect eta tau Kinf v C D F K) (Ici 0)) :
    inner ℝ F (selectedBank eta tau Kinf v C D F K) = tau * Kinf := by
  have hq : IntegrableOn (fun t ↦ bankPerpendicular F
      (endogenousWriterDefect eta tau Kinf v C D F K t)) (Ioi 0) :=
    (bankPerpendicular F).integrable_comp (hi.mono_set Ioi_subset_Ici_self)
  unfold selectedBank
  rw [inner_add_right, inner_add_right, endogenous_calibration tau Kinf F hF,
    bank_perpendicular_orthogonal F hF, add_zero]
  have hiq := (innerSL ℝ F).integral_comp_comm hq
  simp only [innerSL_apply_apply, bank_perpendicular_orthogonal F hF, integral_zero] at hiq
  rw [← hiq, add_zero]

end
end MindFormal.A695LearningValue
