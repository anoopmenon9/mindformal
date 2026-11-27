import MindFormal.Chapters.Ch08.EndogenousPerpendicular
import MindFormal.Tools.A695LearningValue.Linear

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact coefficient defect in H7a, with its operator norm. -/
def bankCoefficient (eta tau : ℝ) (C D F : E) : E →L[ℝ] E :=
  eta • (rankOne ℝ C D - tau⁻¹ • (rankOne ℝ C C - rankOne ℝ F F))

def bankForcing (eta Kinf : ℝ) (C F : E) (K : ℝ) : E :=
  eta • (K • C - Kinf • F)

theorem bank_defect_identity (eta tau Kinf : ℝ) (C D F v : E) (K : ℝ) :
    bankCoefficient eta tau C D F v + bankForcing eta Kinf C F K =
      (eta * (K + inner ℝ D v - inner ℝ C v / tau)) • C -
        (eta * (Kinf - inner ℝ F v / tau)) • F := by
  simp only [bankCoefficient, bankForcing, smul_apply,
    sub_apply, rankOne_apply, smul_sub, smul_smul]
  module

theorem bank_coefficient_bound {eta tau : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (C D F : E) :
    ‖bankCoefficient eta tau C D F‖ ≤
      eta * (‖C‖ * ‖D‖ + (‖C‖ + ‖F‖) * ‖C - F‖ / tau) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hb := template_writer_defect C D F v v (K := 0) (L := 0) he ht
  have hid := bank_defect_identity eta tau 0 C D F v 0
  simp only [bankForcing, zero_smul, sub_self, smul_zero, add_zero] at hid
  rw [hid]
  simpa only [sub_self, inner_zero_right, mul_zero, zero_smul, add_zero,
    abs_zero, zero_mul] using hb

theorem bank_forcing_bound {eta tau Kinf : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (C D F : E) (K : ℝ) :
    ‖bankForcing eta Kinf C F K‖ ≤
      eta * |Kinf| * ‖C - F‖ + eta * |K - Kinf| * ‖C‖ := by
  have hb := template_writer_defect C D F (0 : E) 0 (K := K) (L := Kinf) he ht
  have hid := bank_defect_identity eta tau Kinf C D F 0 K
  simp only [map_zero, zero_add] at hid
  rw [hid]
  simpa only [sub_self, inner_zero_right, mul_zero, zero_smul, sub_zero,
    norm_zero, div_zero, zero_div, add_zero, zero_add] using hb

theorem bank_centered_derivative {eta tau Kinf : ℝ} (ht : tau ≠ 0)
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (veq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt v
      ((eta * endogenousResidual tau v C D K t) • C t) t) :
    ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt
      (fun s ↦ v s - endogenousCalibrated tau Kinf F)
      (-(eta / tau * inner ℝ F (v t - endogenousCalibrated tau Kinf F)) • F +
        bankCoefficient eta tau (C t) (D t) F (v t - endogenousCalibrated tau Kinf F) +
        (bankCoefficient eta tau (C t) (D t) F (endogenousCalibrated tau Kinf F) +
          bankForcing eta Kinf (C t) F (K t))) t := by
  filter_upwards [veq] with t ht' ht0
  apply ((ht' ht0).sub_const (endogenousCalibrated tau Kinf F)).congr_deriv
  have hr :
      -(eta / tau * inner ℝ F (v t - endogenousCalibrated tau Kinf F)) • F +
        bankCoefficient eta tau (C t) (D t) F (v t - endogenousCalibrated tau Kinf F) +
        (bankCoefficient eta tau (C t) (D t) F (endogenousCalibrated tau Kinf F) +
          bankForcing eta Kinf (C t) F (K t)) =
      -(eta / tau * inner ℝ F (v t - endogenousCalibrated tau Kinf F)) • F +
        (bankCoefficient eta tau (C t) (D t) F (v t) +
          bankForcing eta Kinf (C t) F (K t)) := by
    rw [map_sub]
    abel
  rw [hr, bank_defect_identity, inner_sub_right]
  dsimp only [endogenousResidual]
  rw [endogenous_calibration tau Kinf F hF]
  match_scalars <;> field_simp [ht]
  ring

/-- Exact finite H7a bound. The coefficient and forcing integrability
here are intermediate data; the source-level theorem derives both. -/
theorem bank_exact_finite {eta tau Kinf H : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (hH : 0 ≤ H) (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt v
      ((eta * endogenousResidual tau v C D K t) • C t) t)
    (hd : IntervalIntegrable (fun t ↦ ‖bankCoefficient eta tau (C t) (D t) F‖)
      volume 0 H)
    (hf : IntervalIntegrable (fun t ↦
      ‖bankCoefficient eta tau (C t) (D t) F (endogenousCalibrated tau Kinf F) +
        bankForcing eta Kinf (C t) F (K t)‖) volume 0 H) :
    ‖v H - endogenousCalibrated tau Kinf F‖ ≤
      (‖v 0 - endogenousCalibrated tau Kinf F‖ +
        ∫ s in (0 : ℝ)..H,
          ‖bankCoefficient eta tau (C s) (D s) F (endogenousCalibrated tau Kinf F) +
            bankForcing eta Kinf (C s) F (K s)‖) *
        Real.exp (∫ s in (0 : ℝ)..H, ‖bankCoefficient eta tau (C s) (D s) F‖) := by
  let star := endogenousCalibrated tau Kinf F
  let e := fun t ↦ v t - star
  have hder := bank_centered_derivative (Kinf := Kinf) ht.ne' v C D F hF K veq
  have hac : AbsolutelyContinuousOnInterval e 0 H :=
    hv.fun_sub (LipschitzWith.const star).lipschitzOnWith.absolutelyContinuousOnInterval
  apply template_energy_gronwall hH hac (by
      filter_upwards [hder] with t hd' hti
      exact (hd' hti.1).differentiableAt) hd hf
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) _ H ⟨hH, le_rfl⟩
  filter_upwards [hder] with t hdt hti
  rw [(hdt hti.1).deriv]
  simp only [inner_add_right, inner_smul_right]
  have hn : -(eta / tau * inner ℝ F (e t)) * inner ℝ (e t) F ≤ 0 := by
    calc
      _ = -(eta / tau * (inner ℝ F (e t)) ^ 2) := by
        rw [real_inner_comm (e t) F]
        ring
      _ ≤ 0 := neg_nonpos.mpr
        (mul_nonneg (div_nonneg he ht.le) (sq_nonneg (inner ℝ F (e t))))
  have hc := (abs_real_inner_le_norm (e t)
    (bankCoefficient eta tau (C t) (D t) F (e t))).trans
      (mul_le_mul_of_nonneg_left
        ((bankCoefficient eta tau (C t) (D t) F).le_opNorm (e t)) (norm_nonneg _))
  have hh := abs_real_inner_le_norm (e t)
    (bankCoefficient eta tau (C t) (D t) F star + bankForcing eta Kinf (C t) F (K t))
  have hc' := (le_abs_self (inner ℝ (e t)
    (bankCoefficient eta tau (C t) (D t) F (e t)))).trans hc
  have hf' := (le_abs_self (inner ℝ (e t)
    (bankCoefficient eta tau (C t) (D t) F star + bankForcing eta Kinf (C t) F (K t)))).trans hh
  rw [inner_add_right] at hf'
  dsimp only [e, star] at hn hc' hf' ⊢
  nlinarith only [hn, hc', hf']

/-- The source's three L1 errors imply integrability of the exact
operator and forcing defects, before a bound on the bank is used. -/
theorem bank_exact_integrable [FiniteDimensional ℝ E]
    {eta tau Kinf : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (C D : ℝ → E) (F : E) (K : ℝ → ℝ)
    (hC : Continuous C) (hD : Continuous D) (hK : Measurable K)
    (hlim : Tendsto C atTop (𝓝 F))
    (hCF : IntegrableOn (fun t ↦ ‖C t - F‖) (Ici 0))
    (hDi : IntegrableOn (fun t ↦ ‖D t‖) (Ici 0))
    (hKi : IntegrableOn (fun t ↦ |K t - Kinf|) (Ici 0)) :
    IntegrableOn (fun t ↦ bankCoefficient eta tau (C t) (D t) F) (Ici 0) ∧
      IntegrableOn (fun t ↦ bankForcing eta Kinf (C t) F (K t)) (Ici 0) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hd := endogenous_defects_integrable he ht C D F K hC hD hK hlim hCF hDi hKi
  constructor
  · apply hd.1.mono'
    · have hc : Continuous (fun t ↦ bankCoefficient eta tau (C t) (D t) F) := by
        unfold bankCoefficient
        have hCD := ((rankOne ℝ).continuous.comp hC).clm_apply hD
        have hCC := ((rankOne ℝ).continuous.comp hC).clm_apply hC
        exact (hCD.sub ((hCC.sub continuous_const).const_smul tau⁻¹)).const_smul eta
      exact hc.aestronglyMeasurable
    · exact .of_forall fun t ↦ bank_coefficient_bound he ht (C t) (D t) F
  · apply hd.2.mono'
    · have hm : Measurable (fun t ↦ bankForcing eta Kinf (C t) F (K t)) := by
        unfold bankForcing
        fun_prop
      exact hm.aestronglyMeasurable
    · exact .of_forall fun t ↦ bank_forcing_bound he ht (C t) (D t) F (K t)

theorem bank_center_forcing_integrable [FiniteDimensional ℝ E]
    {eta tau Kinf : ℝ} (C D : ℝ → E) (F : E) (K : ℝ → ℝ)
    (hd : IntegrableOn (fun t ↦ bankCoefficient eta tau (C t) (D t) F) (Ici 0))
    (hf : IntegrableOn (fun t ↦ bankForcing eta Kinf (C t) F (K t)) (Ici 0)) :
    IntegrableOn (fun t ↦
      bankCoefficient eta tau (C t) (D t) F (endogenousCalibrated tau Kinf F) +
        bankForcing eta Kinf (C t) F (K t)) (Ici 0) :=
  ((ContinuousLinearMap.apply ℝ E (endogenousCalibrated tau Kinf F)).integrable_comp hd).add hf

/-- H7a at its printed, exact operator-norm constant. -/
theorem bank_exact_uniform [FiniteDimensional ℝ E]
    {eta tau Kinf : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hv : ∀ H : ℝ, 0 ≤ H → AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt v
      ((eta * endogenousResidual tau v C D K t) • C t) t)
    (hd : IntegrableOn (fun t ↦ bankCoefficient eta tau (C t) (D t) F) (Ici 0))
    (hf : IntegrableOn (fun t ↦ bankForcing eta Kinf (C t) F (K t)) (Ici 0)) :
    ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ ‖endogenousCalibrated tau Kinf F‖ +
      (‖v 0 - endogenousCalibrated tau Kinf F‖ +
        ∫ s in Ici (0 : ℝ),
          ‖bankCoefficient eta tau (C s) (D s) F (endogenousCalibrated tau Kinf F) +
            bankForcing eta Kinf (C s) F (K s)‖) *
        Real.exp (∫ s in Ici (0 : ℝ), ‖bankCoefficient eta tau (C s) (D s) F‖) := by
  let star := endogenousCalibrated tau Kinf F
  let d := fun t ↦ ‖bankCoefficient eta tau (C t) (D t) F‖
  let f := fun t ↦ ‖bankCoefficient eta tau (C t) (D t) F star +
    bankForcing eta Kinf (C t) F (K t)‖
  have hdn : IntegrableOn d (Ici 0) := hd.norm
  have hfi : IntegrableOn f (Ici 0) := (bank_center_forcing_integrable C D F K hd hf).norm
  intro t ht0
  have hdi : IntervalIntegrable d volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr (hdn.mono_set Icc_subset_Ici_self)
  have hff : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr (hfi.mono_set Icc_subset_Ici_self)
  have hb := bank_exact_finite he ht ht0 v C D F hF K (hv t ht0) veq hdi hff
  have hdl := nonnegative_integral_le_halfline d hdn (fun _ _ ↦ norm_nonneg _) ht0
  have hfl := nonnegative_integral_le_halfline f hfi (fun _ _ ↦ norm_nonneg _) ht0
  have hg : (‖v 0 - star‖ + ∫ s in (0 : ℝ)..t, f s) *
      Real.exp (∫ s in (0 : ℝ)..t, d s) ≤
      (‖v 0 - star‖ + ∫ s in Ici (0 : ℝ), f s) *
        Real.exp (∫ s in Ici (0 : ℝ), d s) := by
    apply mul_le_mul (add_le_add le_rfl hfl) (Real.exp_le_exp.mpr hdl)
      (Real.exp_pos _).le
    exact add_nonneg (norm_nonneg _) (integral_nonneg (fun _ ↦ norm_nonneg _))
  have hn := norm_le_norm_sub_add (v t) star
  exact hn.trans (by linarith only [hb.trans hg])

end
end MindFormal.A695LearningValue
