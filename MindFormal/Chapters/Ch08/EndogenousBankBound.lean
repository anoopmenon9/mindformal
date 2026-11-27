import MindFormal.Chapters.Ch08.TemplateErrors

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The noncircular boundedness step for H7a. This file works with the
complete identity-axis ODE. Identification with an endogenous reference and
the infinite-time selection formula are separate remaining applications. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem presence_bound_of_limit (C : ℝ → E) (F : E)
    (hC : ContinuousOn C (Ici 0)) (hlim : Tendsto C atTop (𝓝 F)) :
    ∃ P : ℝ,0 ≤ P ∧ ∀ t ∈ Ici (0:ℝ),‖C t‖ ≤ P := by
  obtain ⟨T,hT⟩ := Metric.tendsto_atTop.mp hlim 1 (by norm_num)
  let H := max (0:ℝ) T
  let c : C(Icc (0:ℝ) H,E) :=
    ⟨fun t ↦ C t,hC.comp_continuous continuous_subtype_val (fun t ↦ t.property.1)⟩
  refine ⟨‖c‖+‖F‖+1,by positivity,fun t ht ↦ ?_⟩
  by_cases h : t ≤ H
  · have hb := c.norm_coe_le_norm ⟨t,ht,h⟩
    change ‖C t‖ ≤ ‖c‖ at hb
    linarith [norm_nonneg F]
  · have hd := hT t ((le_max_right (0:ℝ) T).trans (le_of_not_ge h))
    have hn : ‖C t‖ ≤ dist (C t) F+‖F‖ := by
      simpa only [dist_eq_norm] using norm_le_norm_sub_add (C t) F
    linarith [norm_nonneg c]

def endogenousDefectBound (eta tau : ℝ) (C D : ℝ → E) (F : E) (t : ℝ) : ℝ :=
  eta*(‖C t‖*‖D t‖+(‖C t‖+‖F‖)*‖C t-F‖/tau)

def endogenousForcingBound (eta Kinf : ℝ) (C : ℝ → E) (F : E) (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  eta * |Kinf| * ‖C t-F‖+eta * |K t-Kinf| * ‖C t‖

omit [InnerProductSpace ℝ E] in
/-- The source's presence/derivative/delivery errors imply integrability
of coefficient and forcing bounds BEFORE any bound on the bank is used. -/
theorem endogenous_defects_integrable {eta tau Kinf : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (C D : ℝ → E) (F : E) (K : ℝ → ℝ)
    (hC : Continuous C) (hD : Continuous D) (hK : Measurable K)
    (hlim : Tendsto C atTop (𝓝 F))
    (hCF : IntegrableOn (fun t ↦ ‖C t-F‖) (Ici 0))
    (hDi : IntegrableOn (fun t ↦ ‖D t‖) (Ici 0))
    (hKi : IntegrableOn (fun t ↦ |K t-Kinf|) (Ici 0)) :
    IntegrableOn (endogenousDefectBound eta tau C D F) (Ici 0) ∧
      IntegrableOn (endogenousForcingBound eta Kinf C F K) (Ici 0) := by
  obtain ⟨P,hP,hb⟩ := presence_bound_of_limit C F hC.continuousOn hlim
  have hdmajor : IntegrableOn (fun t ↦ eta*(P*‖D t‖+(P+‖F‖)*‖C t-F‖/tau)) (Ici 0) :=
    ((hDi.const_mul P).add ((hCF.const_mul (P+‖F‖)).div_const tau)).const_mul eta
  have hfmajor : IntegrableOn (fun t ↦ eta * |Kinf| * ‖C t-F‖+eta*P * |K t-Kinf|) (Ici 0) :=
    (hCF.const_mul (eta * |Kinf|)).add (hKi.const_mul (eta*P))
  constructor
  · apply hdmajor.mono'
    · exact (by unfold endogenousDefectBound; fun_prop :
        Continuous (endogenousDefectBound eta tau C D F)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht0
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [endogenousDefectBound]; positivity)]
      dsimp [endogenousDefectBound]
      gcongr <;> exact hb t ht0
  · apply hfmajor.mono'
    · exact ((((hC.sub continuous_const).norm.measurable.const_mul (eta * |Kinf|))).add
        (((hK.sub_const Kinf).abs.const_mul eta).mul hC.norm.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht0
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [endogenousForcingBound]; positivity)]
      dsimp [endogenousForcingBound]
      have hh := mul_le_mul_of_nonneg_left (hb t ht0) (mul_nonneg he (abs_nonneg (K t-Kinf)))
      nlinarith only [hh]

/-- The limiting calibrated component is computed from F and delivery. -/
def endogenousCalibrated (tau Kinf : ℝ) (F : E) : E := (tau*Kinf/‖F‖^2) • F

theorem endogenous_calibration (tau Kinf : ℝ) (F : E) (hF : F ≠ 0) :
    inner ℝ F (endogenousCalibrated tau Kinf F) = tau*Kinf := by
  simp only [endogenousCalibrated,inner_smul_right,real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hF))

theorem endogenous_zero_reference {eta tau Kinf : ℝ} (ht : tau ≠ 0) (F : E) (hF : F ≠ 0) :
    (eta*(Kinf-inner ℝ F (endogenousCalibrated tau Kinf F)/tau)) • F = 0 := by
  rw [endogenous_calibration tau Kinf F hF]
  simp [ht]

/-- Finite complete-writer Gronwall centered at the computed calibrated
component. This step does not assume integrability of defect times bank. -/
theorem endogenous_bank_finite {eta tau Kinf H : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (hH : 0 ≤ H) (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t,t ∈ Ioo 0 H → HasDerivAt v
      ((eta*(K t+inner ℝ (D t) (v t)-inner ℝ (C t) (v t)/tau)) • C t) t)
    (hd : IntervalIntegrable (endogenousDefectBound eta tau C D F) volume 0 H)
    (hf : IntervalIntegrable (endogenousForcingBound eta Kinf C F K) volume 0 H) :
    ∀ t ∈ Icc (0:ℝ) H,‖v t-endogenousCalibrated tau Kinf F‖ ≤
      (‖v 0-endogenousCalibrated tau Kinf F‖+
        ‖endogenousCalibrated tau Kinf F‖*(∫ s in (0:ℝ)..H,endogenousDefectBound eta tau C D F s)+
        (∫ s in (0:ℝ)..H,endogenousForcingBound eta Kinf C F K s))*
          Real.exp (∫ s in (0:ℝ)..H,endogenousDefectBound eta tau C D F s) := by
  let star := endogenousCalibrated tau Kinf F
  have heq : ∀ᵐ t,t ∈ Ioo 0 H → HasDerivAt (fun _ : ℝ ↦ star)
      ((eta*(Kinf-inner ℝ F star/tau)) • F) t := by
    filter_upwards [] with t _
    rw [endogenous_zero_reference ht.ne' F hF]
    exact hasDerivAt_const t star
  exact complete_template_error v (fun _ ↦ star) C D (fun _ ↦ F) K (fun _ ↦ Kinf)
    he ht hH hv (LipschitzWith.const star).lipschitzOnWith.absolutelyContinuousOnInterval
      veq heq (fun _ _ ↦ le_rfl)
    le_rfl hd hf

theorem nonnegative_integral_le_halfline (f : ℝ → ℝ) (hf : IntegrableOn f (Ici 0))
    (hf0 : ∀ t ∈ Ici (0:ℝ),0 ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t,f s) ≤ ∫ s in Ici (0:ℝ),f s := by
  rw [intervalIntegral.integral_of_le ht]
  apply integral_mono_measure
    (Measure.restrict_mono_set _ (fun _ hs ↦ hs.1.le)) _ hf
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  exact hf0 s hs

/-- H7a's required uniform-bank step from complete ODE data and the
already derived integrable coefficient/forcing bounds. Only afterwards may
the product of coefficient defect with the bank be declared integrable. -/
theorem endogenous_bank_uniform {eta tau Kinf : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hv : ∀ H : ℝ,0 ≤ H → AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t,t ∈ Ioi (0:ℝ) → HasDerivAt v
      ((eta*(K t+inner ℝ (D t) (v t)-inner ℝ (C t) (v t)/tau)) • C t) t)
    (hd : IntegrableOn (endogenousDefectBound eta tau C D F) (Ici 0))
    (hf : IntegrableOn (endogenousForcingBound eta Kinf C F K) (Ici 0)) :
    ∃ B : ℝ,0 ≤ B ∧ ∀ t ∈ Ici (0:ℝ),‖v t‖ ≤ B := by
  let d := endogenousDefectBound eta tau C D F
  let f := endogenousForcingBound eta Kinf C F K
  let star := endogenousCalibrated tau Kinf F
  let Dtotal := ∫ s in Ici (0:ℝ),d s
  let Ftotal := ∫ s in Ici (0:ℝ),f s
  let B := ‖star‖+(‖v 0-star‖+‖star‖*Dtotal+Ftotal)*Real.exp Dtotal
  have hd0 (t : ℝ) : 0 ≤ d t := by dsimp [d,endogenousDefectBound]; positivity
  have hf0 (t : ℝ) : 0 ≤ f t := by dsimp [f,endogenousForcingBound]; positivity
  have hDt : 0 ≤ Dtotal := integral_nonneg (fun s ↦ hd0 s)
  have hFt : 0 ≤ Ftotal := integral_nonneg (fun s ↦ hf0 s)
  refine ⟨B,by dsimp [B]; positivity,fun t ht0 ↦ ?_⟩
  have hdi : IntervalIntegrable d volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      (hd.mono_set (Icc_subset_Ici_self))
  have hfi : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr
      (hf.mono_set (Icc_subset_Ici_self))
  have heq : ∀ᵐ s,s ∈ Ioo 0 t → HasDerivAt v
      ((eta*(K s+inner ℝ (D s) (v s)-inner ℝ (C s) (v s)/tau)) • C s) s := by
    filter_upwards [veq] with s hs hst
    exact hs hst.1
  have hb := endogenous_bank_finite he ht ht0 v C D F hF K (hv t ht0) heq hdi hfi t
    ⟨ht0,le_rfl⟩
  have hdle := nonnegative_integral_le_halfline d hd (fun s _ ↦ hd0 s) ht0
  have hfle := nonnegative_integral_le_halfline f hf (fun s _ ↦ hf0 s) ht0
  have hg : (‖v 0-star‖+‖star‖*(∫ s in (0:ℝ)..t,d s)+(∫ s in (0:ℝ)..t,f s))*
      Real.exp (∫ s in (0:ℝ)..t,d s) ≤
      (‖v 0-star‖+‖star‖*Dtotal+Ftotal)*Real.exp Dtotal := by
    apply mul_le_mul _ (Real.exp_le_exp.mpr hdle) (Real.exp_pos _).le
      (by positivity)
    gcongr
  calc
    ‖v t‖ ≤ ‖v t-star‖+‖star‖ := norm_le_norm_sub_add _ _
    _ ≤ (‖v 0-star‖+‖star‖*Dtotal+Ftotal)*Real.exp Dtotal+‖star‖ :=
      add_le_add (hb.trans hg) le_rfl
    _ = B := by dsimp [B]; ring

/-- The actual difference between the endogenous writer and the limiting
rank-one stable writer. This definition keeps the derivative forecast term. -/
def endogenousWriterDefect (eta tau Kinf : ℝ) (v C D : ℝ → E)
    (F : E) (K : ℝ → ℝ) (t : ℝ) : E :=
  (eta*(K t+inner ℝ (D t) (v t)-inner ℝ (C t) (v t)/tau)) • C t-
    (eta*(Kinf-inner ℝ F (v t)/tau)) • F

/-- The source coefficient/forcing bounds dominate the exact defect. -/
theorem endogenous_writer_defect_bound {eta tau Kinf : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (v C D : ℝ → E) (F : E) (K : ℝ → ℝ) (t : ℝ) :
    ‖endogenousWriterDefect eta tau Kinf v C D F K t‖ ≤
      endogenousDefectBound eta tau C D F t*‖v t‖+
        endogenousForcingBound eta Kinf C F K t := by
  simpa [endogenousWriterDefect,endogenousDefectBound,endogenousForcingBound] using
    (template_writer_defect (C t) (D t) F (v t) (v t)
      (eta := eta) (tau := tau) (K := K t) (L := Kinf) he ht)

omit [InnerProductSpace ℝ E] in
/-- Integrability of defect times bank is derived only AFTER a uniform
bank bound. It is not a premise of the Gronwall argument above. -/
theorem endogenous_defect_bank_integrable {eta tau : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (v C D : ℝ → E) (F : E) (hv : Continuous v)
    (hd : IntegrableOn (endogenousDefectBound eta tau C D F) (Ici 0))
    {B : ℝ} (hb : ∀ t ∈ Ici (0:ℝ),‖v t‖ ≤ B) :
    IntegrableOn (fun t ↦ endogenousDefectBound eta tau C D F t*‖v t‖) (Ici 0) := by
  apply (hd.mul_const B).mono'
  · exact hd.aestronglyMeasurable.mul hv.norm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht0
    have hd0 : 0 ≤ endogenousDefectBound eta tau C D F t := by
      dsimp [endogenousDefectBound]; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hd0 (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb t ht0) hd0

/-- A finite-dimensional reference's full forcing error is integrable
once the noncircular uniform bound has been established. -/
theorem endogenous_actual_defect_integrable [FiniteDimensional ℝ E]
    {eta tau Kinf : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (v C D : ℝ → E) (F : E) (K : ℝ → ℝ)
    (hv : Continuous v) (hC : Continuous C) (hD : Continuous D) (hK : Measurable K)
    (hd : IntegrableOn (endogenousDefectBound eta tau C D F) (Ici 0))
    (hf : IntegrableOn (endogenousForcingBound eta Kinf C F K) (Ici 0))
    {B : ℝ} (hb : ∀ t ∈ Ici (0:ℝ),‖v t‖ ≤ B) :
    IntegrableOn (endogenousWriterDefect eta tau Kinf v C D F K) (Ici 0) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hp := endogenous_defect_bank_integrable he ht v C D F hv hd hb
  apply (hp.add hf).mono'
  · have hm : Measurable (endogenousWriterDefect eta tau Kinf v C D F K) := by
      unfold endogenousWriterDefect
      fun_prop
    exact hm.aestronglyMeasurable
  · exact (Eventually.of_forall fun t ↦ endogenous_writer_defect_bound he ht v C D F K t)

end
end MindFormal
