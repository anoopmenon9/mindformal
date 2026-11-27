import MindFormal.Run.A695LogicPaper.UnitAdmission
import MindFormal.Tools.A695LogicPaper.PhysicalClock

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set
open scoped NNReal

variable {N n : ℕ} {V Λ J : Type*}

/-- The full deterministic physical-time change. The trace-rate and
horizon indices retain their identities while their numerical rates and
durations change. All primitive mechanisms and original columns remain. -/
def rescale (I : EquationInstance N n V Λ J) (γ : ℝ≥0) (hγ : 0 < γ) :
    EquationInstance N n V Λ J where
  activity := { I.activity with
    ν := γ*I.activity.ν
    ν_pos := mul_pos hγ I.activity.ν_pos }
  transform := I.transform
  β := I.β
  η := fun b ↦ γ*I.η b
  τ := fun t ↦ I.τ t/γ
  rate := fun l ↦ γ*I.rate l
  sensed := I.sensed
  primary := I.primary
  drive := I.drive
  residue := I.residue
  presence := I.presence
  delivery := fun u b ↦ γ*I.delivery u b
  response := fun z ↦ I.response ((γ:ℝ)⁻¹ • z)
  gain := fun z ↦ γ*I.gain ((γ:ℝ)⁻¹ • z)
  reads := I.reads
  pause := fun c ↦ I.pause c/γ
  amplitude := fun z i j ↦ Real.sqrt (γ:ℝ)*I.amplitude z i j

variable [Fintype V] [Fintype Λ] [Fintype J]

/-- Full drift regularity survives the clock change. In particular the
response and gain see the inverse-scaled residual, rather than a new
unrelated argument. -/
theorem regular {I : EquationInstance N n V Λ J} (A : InstanceAdmission I)
    (γ : ℝ≥0) (hγ : 0 < γ) : PresenceIndependentRegularity (rescale I γ hγ).drift := by
  refine {
    transform := A.regular.transform
    drive := A.regular.drive
    residue := A.regular.residue
    presence := A.regular.presence
    reward := ?_
    response := ?_
    gain := ?_
    beta_nonnegative := A.regular.beta_nonnegative
    beta_le_one := A.regular.beta_le_one
    drive_growth := A.regular.drive_growth
    reward_growth := ?_
    response_growth := ?_
    gain_bound := ?_ }
  · exact UnitTransport.balls_postcomp A.regular.reward (UnitTransport.scalar γ)
  · exact A.regular.response.comp (UnitTransport.scalar (γ:ℝ)⁻¹).lipschitzWith.locallyLipschitz
  · exact UnitTransport.balls_postcomp
      (UnitTransport.balls_precomp A.regular.gain (UnitTransport.scalar (γ:ℝ)⁻¹)
        (fun z hz ↦ by
          change 0 ≤ (γ:ℝ)⁻¹ • z
          exact smul_nonneg (inv_nonneg.mpr γ.2) hz)) (UnitTransport.scalar γ)
  · exact UnitTransport.growth_postcomp A.regular.reward_growth (UnitTransport.scalar γ)
  · obtain ⟨K,hK,hf⟩ := A.regular.response_growth
    have hf' : PrimitiveGrowth I.response univ := ⟨K,hK,fun z _ ↦ hf z⟩
    obtain ⟨L,hL,hg⟩ := UnitTransport.growth_precomp hf'
      (UnitTransport.scalar (γ:ℝ)⁻¹) (fun _ _ ↦ mem_univ _)
    exact ⟨L,hL,fun z ↦ hg z (mem_univ _)⟩
  · obtain ⟨K,hK,hKz⟩ := A.regular.gain_bound
    refine ⟨γ*K,mul_nonneg γ.2 hK,fun z hz ↦ ?_⟩
    change |(γ:ℝ)*I.gain ((γ:ℝ)⁻¹ • z)| ≤ _
    rw [abs_mul,abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_left
      (hKz _ (smul_nonneg (inv_nonneg.mpr γ.2) hz)) γ.2

end
end MindFormal.A695LogicPaper.ClockTransport
