import MindFormal.Run.GroupsWorld.ConditionalImage
import MindFormal.Tools.GroupsWorld.CertifiedWaiting
set_option linter.style.header false

/-! GW1.14's actual kernel lower bound implies the certified-survivor
recurrence. The code is integrated out, and failure is accumulated once. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set

variable {Ω X Q R : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q] [MeasurableSpace R]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem recordKernel_conditional_set {enter : Ω → X} {code : Ω → Q} {decode : Q → R}
    (he : Measurable enter) (hc : Measurable code) (hd : Measurable decode)
    {S : Set R} (hS : MeasurableSet S) :
    μ[((decode ∘ code) ⁻¹' S).indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ (recordKernel μ enter code decode (enter ω)).real S := by
  have : IsMarkovKernel (recordKernel μ enter code decode) :=
    recordKernel_probability μ enter code hd
  have h := recordKernel_conditional_bounded μ enter code he hc hd
    (S.indicator (1 : R → ℝ)) (measurable_const.indicator hS)
    (C := 1) (by intro r; by_cases hr : r ∈ S <;> simp [hr])
  have hi : (fun ω ↦ S.indicator (1 : R → ℝ) (decode (code ω))) =
      ((decode ∘ code) ⁻¹' S).indicator (1 : Ω → ℝ) := by
    rfl
  rw [hi] at h
  filter_upwards [h] with ω hω
  rw [integral_indicator hS] at hω
  simp only [Pi.one_apply] at hω
  rw [setIntegral_const] at hω
  simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hω

theorem kernel_certified_survival_step {enter : Ω → X} {code : Ω → Q} {decode : Q → R}
    (he : Measurable enter) (hc : Measurable code) (hd : Measurable decode)
    {S : Set R} (hS : MeasurableSet S) {E next : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.comap enter inferInstance] E)
    (hn : next ⊆ E \ ((decode ∘ code) ⁻¹' S)) {p : ℝ}
    (hp : ∀ᵐ ω ∂μ, ω ∈ E → p ≤
      (recordKernel μ enter code decode (enter ω)).real S) :
    μ.real next ≤ (1 - p) * μ.real E := by
  apply certified_survival_step he.comap_le hE ((hd.comp hc) hS) hn
  filter_upwards [hp, recordKernel_conditional_set he hc hd hS] with ω hpω hcω hω
  rw [hcω]
  exact hpω hω

end
end MindFormal.GroupsWorld
