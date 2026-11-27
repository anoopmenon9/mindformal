import Mathlib
set_option linter.style.header false

/-! Conditional expectations on event and nonevent episodes. Products remain
inside their integrals; no independence or stationary existence is assumed. -/
namespace MindFormal.EncounterIncidence
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def conditionalPresence (C : Ω → ℝ) (A : Set Ω) : ℝ := ∫ ω, C ω ∂μ[|A]

def incidence (C : Ω → ℝ) (A : Set Ω) : ℝ :=
  (∫ ω in A, C ω ∂μ) / (∫ ω, C ω ∂μ)

theorem conditionalPresence_eq (C : Ω → ℝ) (A : Set Ω) :
    conditionalPresence μ C A = (∫ ω in A, C ω ∂μ) / μ.real A := by
  simp [conditionalPresence, ProbabilityTheory.cond, integral_smul_measure,
    measureReal_def, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

theorem conditionalPresence_nonneg {C : Ω → ℝ} (A : Set Ω)
    (hC : ∀ ω, 0 ≤ C ω) : 0 ≤ conditionalPresence μ C A :=
  integral_nonneg hC

theorem conditional_partition [IsProbabilityMeasure μ] {C : Ω → ℝ} {A : Set Ω}
    (hA : MeasurableSet A) (hC : Integrable C μ)
    (hp : 0 < μ.real A) (hp1 : μ.real A < 1) :
    (∫ ω in A, C ω ∂μ) = μ.real A * conditionalPresence μ C A ∧
    (∫ ω in Aᶜ, C ω ∂μ) = (1 - μ.real A) * conditionalPresence μ C Aᶜ ∧
    (∫ ω, C ω ∂μ) = μ.real A * conditionalPresence μ C A +
      (1 - μ.real A) * conditionalPresence μ C Aᶜ := by
  have hcompl : μ.real Aᶜ = 1 - μ.real A := by
    simpa using measureReal_compl (μ := μ) hA
  have he : (∫ ω in A, C ω ∂μ) = μ.real A * conditionalPresence μ C A := by
    rw [conditionalPresence_eq, mul_div_cancel₀ _ hp.ne']
  have hn : (∫ ω in Aᶜ, C ω ∂μ) =
      (1 - μ.real A) * conditionalPresence μ C Aᶜ := by
    rw [conditionalPresence_eq, hcompl, mul_div_cancel₀ _ (sub_pos.mpr hp1).ne']
  exact ⟨he, hn, by rw [← he, ← hn, integral_add_compl hA hC]⟩

/-- The other-content and covariance terms are retained as joint moments.
The balance is the source's explicitly assumed stationary specialization,
not an assertion that an arbitrary input stream has such a regime. -/
structure StationaryMoments (C V H Q : Ω → ℝ) (A : Set Ω) (d₀ d₁ : ℝ) : Prop where
  presence_integrable : Integrable C μ
  value_integrable : Integrable V μ
  retention_integrable : Integrable H μ
  retention_value_integrable : Integrable (fun ω ↦ H ω * V ω) μ
  other_integrable : Integrable (fun ω ↦ C ω * Q ω) μ
  mean_retention_pos : 0 < ∫ ω, H ω ∂μ
  balance : (∫ ω, H ω * V ω ∂μ) = d₀ * (∫ ω, C ω ∂μ) +
    d₁ * (∫ ω in A, C ω ∂μ) + (∫ ω, C ω * Q ω ∂μ)

def jointCovariance (H V : Ω → ℝ) : ℝ :=
  (∫ ω, H ω * V ω ∂μ) - (∫ ω, H ω ∂μ) * (∫ ω, V ω ∂μ)

def learningScale (C H : Ω → ℝ) : ℝ := (∫ ω, C ω ∂μ) / (∫ ω, H ω ∂μ)

def learnedResidual (C V H Q : Ω → ℝ) (d₀ : ℝ) : ℝ :=
  d₀ * learningScale μ C H +
    ((∫ ω, C ω * Q ω ∂μ) - jointCovariance μ H V) / (∫ ω, H ω ∂μ)

theorem mean_value_decomposition {C V H Q : Ω → ℝ} {A : Set Ω} {d₀ d₁ : ℝ}
    (M : StationaryMoments μ C V H Q A d₀ d₁)
    (hC : 0 < ∫ ω, C ω ∂μ) :
    (∫ ω, V ω ∂μ) = learnedResidual μ C V H Q d₀ +
      d₁ * learningScale μ C H * incidence μ C A := by
  have hH := M.mean_retention_pos.ne'
  unfold learnedResidual learningScale jointCovariance incidence
  field_simp [hH, hC.ne']
  nlinarith [M.balance]

theorem calibrated_mean {C V H Q : Ω → ℝ} {A : Set Ω} {d₀ d₁ : ℝ}
    (M : StationaryMoments μ C V H Q A d₀ d₁)
    (hC : 0 < ∫ ω, C ω ∂μ) (hd₁ : 0 < d₁) :
    ((∫ ω, V ω ∂μ) - learnedResidual μ C V H Q d₀) /
      (d₁ * learningScale μ C H) = incidence μ C A := by
  have hs : 0 < d₁ * learningScale μ C H :=
    mul_pos hd₁ (div_pos hC M.mean_retention_pos)
  rw [mean_value_decomposition μ M hC]
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne']

end
end MindFormal.EncounterIncidence
