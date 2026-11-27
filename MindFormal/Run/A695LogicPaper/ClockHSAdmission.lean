import MindFormal.Run.A695LogicPaper.ClockAdmission

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set GroupsWorld
open scoped NNReal

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]

/-- General finite original-source Hilbert loadings are multiplied by
the square root of the physical rate. Shared columns are never split. -/
def hsAdmission {I : EquationInstance N n V Λ J} (A : HSInstanceAdmission I)
    (γ : ℝ≥0) (hγ : 0 < γ) : HSInstanceAdmission (rescale I γ hγ) where
  toDeterministicAdmission := deterministicAdmissionOfFinite
    (admitted (Units.finiteAdmission A) γ hγ)
  rows z := Real.sqrt (γ:ℝ) • A.rows z
  coordinate z i j := by
    change Real.sqrt (γ:ℝ)*A.rows z i j=_
    rw [A.coordinate]
    rfl
  amplitude_lipschitz := by
    simpa only [Function.comp_def,smul_apply,ContinuousLinearMap.id_apply]
      using UnitTransport.balls_postcomp A.amplitude_lipschitz
        (Real.sqrt (γ:ℝ) • ContinuousLinearMap.id ℝ
          (HilbertLoading (CoordinateIndex (Fin N) n V Λ) J))
  amplitude_growth := by
    simpa only [Function.comp_def,smul_apply,ContinuousLinearMap.id_apply]
      using UnitTransport.growth_postcomp A.amplitude_growth
        (Real.sqrt (γ:ℝ) • ContinuousLinearMap.id ℝ
          (HilbertLoading (CoordinateIndex (Fin N) n V Λ) J))
  activity_amplitude_bounded := by
    obtain ⟨K,hK⟩ := A.activity_amplitude_bounded
    refine ⟨Real.sqrt (γ:ℝ)*K,fun z hz i ↦ ?_⟩
    change ‖Real.sqrt (γ:ℝ) • A.rows z (.inr (.inl i))‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK z hz i) (Real.sqrt_nonneg _)
  activity_noise_present := (admitted (Units.finiteAdmission A) γ hγ).activity_noise_present
  relation_noise_present := (admitted (Units.finiteAdmission A) γ hγ).relation_noise_present
  value_noise_present := (admitted (Units.finiteAdmission A) γ hγ).value_noise_present
  trace_noise_zero := (admitted (Units.finiteAdmission A) γ hγ).trace_noise_zero

end
end MindFormal.A695LogicPaper.ClockTransport
