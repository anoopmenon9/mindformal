import MindFormal.Run.RangedStoppedEnergy
import MindFormal.Run.OwnIntegral
set_option linter.style.header false

/-! The original experiment's innovation is the ranged bridge's existing
global innovation. This transfers the proved optional-stopping mean to the
physical own-noise run without constructing another driver or solver. -/
namespace MindFormal.StateExperiment
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

theorem ownPath_eq_globalInnovation : ∀ᵐ ω ∂E.ground.μ, ∀ t c,
    E.ownPath t ω c = E.bridge.globalInnovation t ω c := by
  filter_upwards [E.ownPath_eq, E.ownPath_ae_level, E.bridge.globalInnovation_eq]
    with ω ho ⟨k, hk⟩ hg t c
  exact (ho k hk t c).trans (hg k hk t c).symm

theorem ownPath_stopped_mean (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ C ^ 2)
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτH : ∀ᵐ ω ∂E.ground.μ, τ ω ≤ E.horizon) :
    Integrable (fun ω ↦ E.ownPath (τ ω) ω c) E.ground.μ ∧
      (∫ ω, E.ownPath (τ ω) ω c ∂E.ground.μ) = 0 := by
  obtain ⟨G, hG⟩ := extendedAmplitude_activity_le E.admission
  obtain ⟨Ka, hKa⟩ := extendedAmplitude_growth E.admission
  have hb : ∀ a, ∑ j, (E.bridge.amp a c j) ^ 2 ≤ C ^ 2 := by
    intro a
    exact extendedAmplitude_row_le E.mind
      (R := ‖a.2.2‖) (U := ‖a.1‖) (fun z hz _ _ ↦ hC z hz) le_rfl le_rfl
  have hm := E.bridge.globalInnovation_stopped_mean hG hKa c hb τ hτ hτH
  have he : (fun ω ↦ E.ownPath (τ ω) ω c) =ᵐ[E.ground.μ]
      fun ω ↦ E.bridge.globalInnovation (τ ω) ω c :=
    E.ownPath_eq_globalInnovation.mono fun ω h ↦ h (τ ω) c
  exact ⟨hm.1.congr he.symm, (integral_congr_ae he).trans hm.2⟩

end
end MindFormal.StateExperiment
