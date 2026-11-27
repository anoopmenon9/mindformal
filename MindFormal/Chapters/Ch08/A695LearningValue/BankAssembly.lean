import MindFormal.Chapters.Ch08.A695LearningValue.BankNative

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

def exactBankBound (eta tau Kinf : ℝ) (v C D : ℝ → E) (F : E) (K : ℝ → ℝ) : ℝ :=
  ‖endogenousCalibrated tau Kinf F‖ +
    (‖v 0 - endogenousCalibrated tau Kinf F‖ +
      ∫ s in Ici (0 : ℝ),
        ‖bankCoefficient eta tau (C s) (D s) F (endogenousCalibrated tau Kinf F) +
          bankForcing eta Kinf (C s) F (K s)‖) *
      Real.exp (∫ s in Ici (0 : ℝ), ‖bankCoefficient eta tau (C s) (D s) F‖)

/-- The full H7a-b conclusions, with exact operator defects and the
unsuppressed continuing-learning convolution and tail. -/
structure BankSettlement (eta tau Kinf : ℝ) (v C D : ℝ → E) (F : E)
    (K : ℝ → ℝ) : Prop where
  coefficient_integrable : IntegrableOn
    (fun t ↦ bankCoefficient eta tau (C t) (D t) F) (Ici 0)
  forcing_integrable : IntegrableOn (fun t ↦ bankForcing eta Kinf (C t) F (K t)) (Ici 0)
  defect_integrable : IntegrableOn (endogenousWriterDefect eta tau Kinf v C D F K) (Ici 0)
  transient_integrable : IntegrableOn (fun t ↦ endogenousResidual tau v C D K t •
    bankPerpendicular F (C t - F)) (Ici 0)
  bounded : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ exactBankBound eta tau Kinf v C D F K
  limit : Tendsto v atTop (𝓝 (selectedBank eta tau Kinf v C D F K))
  formula : selectedBank eta tau Kinf v C D F K =
    endogenousCalibrated tau Kinf F + bankPerpendicular F (v 0) +
      eta • ∫ t in Ioi (0 : ℝ), endogenousResidual tau v C D K t •
        bankPerpendicular F (C t - F)
  calibrated : inner ℝ F (selectedBank eta tau Kinf v C D F K) = tau * Kinf
  selects_iff : ∀ w : E, Tendsto v atTop (𝓝 w) ↔ w = selectedBank eta tau Kinf v C D F K
  rate : ∀ t ∈ Ici (0 : ℝ), ‖v t - selectedBank eta tau Kinf v C D F K‖ ≤
    Real.exp (-(eta * ‖F‖ ^ 2 / tau) * t) *
      ‖bankParallel F (v 0 - endogenousCalibrated tau Kinf F)‖ +
    (∫ s in (0 : ℝ)..t, Real.exp (-(eta * ‖F‖ ^ 2 / tau) * (t - s)) *
      ‖endogenousWriterDefect eta tau Kinf v C D F K s‖) +
    ∫ s in Ioi t, ‖endogenousWriterDefect eta tau Kinf v C D F K s‖

theorem bank_settlement_from_source {eta tau Kinf : ℝ} (he : 0 < eta) (ht : 0 < tau)
    (v C D : ℝ → E) (F : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hvc : Continuous v) (hC : Continuous C) (hD : Continuous D) (hK : Measurable K)
    (hlim : Tendsto C atTop (𝓝 F))
    (hCF : IntegrableOn (fun t ↦ ‖C t - F‖) (Ici 0))
    (hDi : IntegrableOn (fun t ↦ ‖D t‖) (Ici 0))
    (hKi : IntegrableOn (fun t ↦ |K t - Kinf|) (Ici 0))
    (hv : ∀ H : ℝ, 0 ≤ H → AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt v
      ((eta * endogenousResidual tau v C D K t) • C t) t) :
    BankSettlement eta tau Kinf v C D F K := by
  obtain ⟨hd, hf⟩ := bank_exact_integrable he.le ht C D F K hC hD hK hlim hCF hDi hKi
  have hb := bank_exact_uniform he.le ht v C D F hF K hv veq hd hf
  obtain ⟨hdb, hfb⟩ := endogenous_defects_integrable he.le ht C D F K hC hD hK hlim hCF hDi hKi
  have hi := endogenous_actual_defect_integrable he.le ht v C D F K hvc hC hD hK hdb hfb hb
  have hq : IntegrableOn (fun t ↦ bankPerpendicular F
      (endogenousWriterDefect eta tau Kinf v C D F K t)) (Ici 0) :=
    (bankPerpendicular F).integrable_comp hi
  have htrans : IntegrableOn (fun t ↦ endogenousResidual tau v C D K t •
      bankPerpendicular F (C t - F)) (Ici 0) := by
    have hiq := hq.smul eta⁻¹
    apply hiq.congr
    exact .of_forall fun t ↦ by
      change eta⁻¹ • bankPerpendicular F
        (endogenousWriterDefect eta tau Kinf v C D F K t) =
          endogenousResidual tau v C D K t • bankPerpendicular F (C t - F)
      rw [bank_perpendicular_ode eta tau Kinf v C D F hF K, mul_smul, smul_smul]
      simp only [inv_mul_cancel₀ he.ne', one_smul]
  have hl := selected_bank_limit he ht v C D F hF K hv veq hi
  refine ⟨hd, hf, hi, htrans, hb, hl, selected_bank_formula v C D F hF K,
    selected_bank_calibration v C D F hF K hi, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      exact tendsto_nhds_unique hw hl
    · rintro rfl
      exact hl
  · intro t ht0
    exact selected_bank_rate ht ht0 v C D F hF K (hv t ht0) veq hi

end
end MindFormal.A695LearningValue
