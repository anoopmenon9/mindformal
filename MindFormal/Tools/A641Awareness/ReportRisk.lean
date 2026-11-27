import MindFormal.Tools.A641Awareness.DiskProjection

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem bounded_event_risk (S : Set Ω) (hS : MeasurableSet S)
    (loss : Ω → ℝ) (hloss : Integrable loss μ) {d π : ℝ}
    (hprob : 1-π ≤ μ.real S) (hon : ∀ ω ∈ S,loss ω ≤ d^2)
    (hall : ∀ᵐ ω ∂μ,loss ω ≤ 16) :
    (∫ ω,loss ω ∂μ) ≤ d^2+16*π := by
  have hi : Integrable (fun ω ↦ d^2+16*(Sᶜ.indicator (fun _ ↦ (1:ℝ)) ω)) μ :=
    (integrable_const _).add (((integrable_const (1:ℝ)).indicator hS.compl).const_mul 16)
  have hm : (∫ ω,loss ω ∂μ) ≤
      ∫ ω,d^2+16*(Sᶜ.indicator (fun _ ↦ (1:ℝ)) ω) ∂μ := by
    apply integral_mono_ae hloss hi
    filter_upwards [hall] with ω hω
    by_cases hs : ω ∈ S
    · simpa [hs] using hon ω hs
    · rw [indicator_of_mem (show ω ∈ Sᶜ from hs)]
      linarith only [hω,sq_nonneg d]
  have he : (∫ ω,d^2+16*(Sᶜ.indicator (fun _ ↦ (1:ℝ)) ω) ∂μ)=
      d^2+16*μ.real Sᶜ := by
    rw [integral_add (integrable_const _)
      (((integrable_const (1:ℝ)).indicator hS.compl).const_mul 16),
      integral_const_mul,integral_indicator_const (1:ℝ) hS.compl]
    simp
  rw [he] at hm
  have hp := measureReal_add_measureReal_compl (μ:=μ) hS
  simp only [probReal_univ] at hp
  linarith

/-- The explicit success/failure price of the source's bounded disk
output instrument. The failure loss is sixteen because both scored
vectors remain within radius two, including failed native runs. -/
theorem native_report_risk (S : Set Ω) (hS : MeasurableSet S)
    (Z out : Ω → Plane) (hi : Integrable (fun ω ↦ ‖out ω-Z ω‖^2) μ)
    (cost : Ω → ℝ) (hc : Integrable cost μ) {d π K : ℝ}
    (hprob : 1-π ≤ μ.real S) (hon : ∀ ω ∈ S,‖out ω-Z ω‖ ≤ d)
    (hZ : ∀ᵐ ω ∂μ,‖Z ω‖ ≤ 2) (ho : ∀ᵐ ω ∂μ,‖out ω‖ ≤ 2)
    (hcost : (∫ ω,cost ω ∂μ) ≤ K) :
    (∫ ω,‖out ω-Z ω‖^2+cost ω ∂μ) ≤ d^2+16*π+K := by
  have hb := bounded_event_risk S hS (fun ω ↦ ‖out ω-Z ω‖^2) hi hprob
    (fun ω hω ↦ pow_le_pow_left₀ (norm_nonneg _) (hon ω hω) 2)
    (by
      filter_upwards [hZ,ho] with ω hz hout
      have hh := (norm_sub_le (out ω) (Z ω)).trans (by linarith : ‖out ω‖+‖Z ω‖ ≤ 4)
      nlinarith only [hh,norm_nonneg (out ω-Z ω)])
  rw [integral_add hi hc]
  linarith

end
end MindFormal.A641Awareness
