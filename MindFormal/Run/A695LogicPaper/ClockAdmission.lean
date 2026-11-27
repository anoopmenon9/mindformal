import MindFormal.Run.A695LogicPaper.ClockCoefficients

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set
open scoped NNReal

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]

private theorem smul_update {K : Type*} [DecidableEq K] (a : ℝ) (v : K → ℝ) (j : K) (r : ℝ) :
    a • Function.update v j r = Function.update (a • v) j (a*r) := by
  classical
  funext k
  by_cases hk : k=j <;> simp [hk,Pi.smul_apply,smul_eq_mul]

/-- Every admission condition is derived for the same full coefficient
family. In particular unequal rates, all value horizons, both writers and
the nonzero original noise rows survive. -/
theorem admitted {I : EquationInstance N n V Λ J} (A : InstanceAdmission I)
    (γ : ℝ≥0) (hγ : 0 < γ) : InstanceAdmission (rescale I γ hγ) where
  value_dimension := A.value_dimension
  horizon_positive t := div_pos (A.horizon_positive t) hγ
  horizon_distinct := fun s t h ↦ A.horizon_distinct (by
    have he := congrArg (fun z : ℝ ↦ z*γ) h
    simpa [rescale,hγ.ne'] using he)
  rate_positive l := mul_pos hγ (A.rate_positive l)
  rate_distinct := by
    intro s t h
    apply A.rate_distinct
    exact (mul_left_cancel₀ (NNReal.coe_ne_zero.mpr hγ.ne')) h
  learning_positive b := mul_pos hγ (A.learning_positive b)
  binding_positive := A.binding_positive
  binding_lt_one := A.binding_lt_one
  awareness_nonnegative := A.awareness_nonnegative
  pause_positive c := div_pos (A.pause_positive c) hγ
  primary_sensed := A.primary_sensed
  regular := regular A γ hγ
  drive_bounded_lipschitz := A.drive_bounded_lipschitz
  presence_differentiable := A.presence_differentiable
  presence_derivative_lipschitz := A.presence_derivative_lipschitz
  transform_bounded_lipschitz := A.transform_bounded_lipschitz
  response_bounded_lipschitz := UnitTransport.balls_precomp A.response_bounded_lipschitz
    (UnitTransport.scalar (γ:ℝ)⁻¹) (fun _ _ ↦ mem_univ _)
  attention_bounded_lipschitz := A.attention_bounded_lipschitz
  output_bounded_lipschitz := A.output_bounded_lipschitz
  transform_growth := A.transform_growth
  residue_growth := A.residue_growth
  presence_growth := A.presence_growth
  delivery_lipschitz := UnitTransport.balls_postcomp A.delivery_lipschitz (UnitTransport.scalar γ)
  delivery_growth := UnitTransport.growth_postcomp A.delivery_growth (UnitTransport.scalar γ)
  attention_lipschitz := A.attention_lipschitz
  output_lipschitz := A.output_lipschitz
  attention_growth := A.attention_growth
  output_growth := A.output_growth
  drive_nonnegative := A.drive_nonnegative
  drive_input_monotone := A.drive_input_monotone
  drive_attended := A.drive_attended
  drive_magnitude_monotone := A.drive_magnitude_monotone
  drive_magnitude_bounded := A.drive_magnitude_bounded
  drive_zero := A.drive_zero
  presence_nonnegative := A.presence_nonnegative
  presence_monotone := A.presence_monotone
  presence_zero := A.presence_zero
  gain_positive z hz := mul_pos hγ
    (A.gain_positive _ (smul_nonneg (inv_nonneg.mpr γ.2) hz))
  gain_monotone := by
    intro z hz w hw hzw
    apply mul_le_mul_of_nonneg_left _ γ.2
    apply A.gain_monotone
    · exact fun t b ↦ mul_nonneg (inv_nonneg.mpr γ.2) (hz t b)
    · exact fun t b ↦ mul_nonneg (inv_nonneg.mpr γ.2) (hw t b)
    · exact fun t b ↦ mul_le_mul_of_nonneg_left (hzw t b) (inv_nonneg.mpr γ.2)
  delivery_nonnegative u hu := smul_nonneg γ.2 (A.delivery_nonnegative u hu)
  delivery_zero := by change (γ:ℝ) • I.delivery 0=0; rw [A.delivery_zero,smul_zero]
  response_zero := by change I.response ((γ:ℝ)⁻¹ • 0)=0; rw [smul_zero,A.response_zero]
  response_monotone b j := by
    obtain h|h := A.response_monotone b j
    · left
      intro v
      change Monotone (fun r : ℝ ↦ I.response ((γ:ℝ)⁻¹ • Function.update v j r) b)
      simp_rw [smul_update]
      exact (h _).comp (monotone_id.const_mul (inv_nonneg.mpr γ.2))
    · right
      intro v
      change Antitone (fun r : ℝ ↦ I.response ((γ:ℝ)⁻¹ • Function.update v j r) b)
      simp_rw [smul_update]
      exact (h _).comp_monotone (monotone_id.const_mul (inv_nonneg.mpr γ.2))
  attention_activity_monotone := A.attention_activity_monotone
  attention_value_monotone := A.attention_value_monotone
  output_activity_monotone := A.output_activity_monotone
  output_value_monotone := A.output_value_monotone
  amplitude_lipschitz := UnitTransport.balls_postcomp A.amplitude_lipschitz
    (UnitTransport.scalar (Real.sqrt (γ:ℝ)))
  amplitude_growth := UnitTransport.growth_postcomp A.amplitude_growth
    (UnitTransport.scalar (Real.sqrt (γ:ℝ)))
  activity_amplitude_bounded := by
    obtain ⟨K,hK⟩ := A.activity_amplitude_bounded
    refine ⟨Real.sqrt (γ:ℝ)*K,fun z hz i ↦ ?_⟩
    change ‖Real.sqrt (γ:ℝ) • I.amplitude z (.inr (.inl i))‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK z hz i) (Real.sqrt_nonneg _)
  activity_noise_present z hz i := smul_ne_zero (Real.sqrt_pos.mpr hγ).ne'
    (A.activity_noise_present z hz i)
  relation_noise_present z hz i j := smul_ne_zero (Real.sqrt_pos.mpr hγ).ne'
    (A.relation_noise_present z hz i j)
  value_noise_present z hz i t := smul_ne_zero (Real.sqrt_pos.mpr hγ).ne'
    (A.value_noise_present z hz i t)
  trace_noise_zero z i l j := by
    change Real.sqrt (γ:ℝ)*I.amplitude z (.inr (.inr (.inr (i,l)))) j=0
    rw [A.trace_noise_zero,mul_zero]

end
end MindFormal.A695LogicPaper.ClockTransport
