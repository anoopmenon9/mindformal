import MindFormal.Tools.GroupsWorld.HilbertHorizon
import MindFormal.Tools.GroupsWorld.InitialEventPaths
import MindFormal.Tools.GroupsWorld.LocalProperties
set_option linter.style.header false

/-! Horizon consistency after nonlinear state localization. The argument
uses simultaneous cutoff identities, so it retains the original drivers. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {c d : HSLocalCoeff ℱ I J} {S T : ℝ≥0} {mask : I → Bool}
  {x₀ : Ω → I → ℝ}

namespace HSLocalCoeff.Realization

theorem eq_horizon (r : c.Realization hB T (.floor mask) x₀)
    (r' : d.Realization hB S (.floor mask) x₀)
    (hST : S ≤ T) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hβ : ∀ z x, c.drift z x = d.drift z x)
    (ha : ∀ z x, c.amp z x = d.amp z x) :
    ∀ᵐ ω ∂μ, ∀ t, r.path (min t S) ω = r'.path t ω := by
  have hc (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t, r.cutoffs k (min t S) ω = r'.cutoffs k t ω := by
    have hs : (d.truncate k).IsSolution (T := T) hB (.floor mask) x₀ (r.cutoffs k) :=
      (r.solves k).congr_coeff (.of_forall fun _ ↦ rfl) (fun z x ↦ hβ z (clampBox k x))
        (fun z x ↦ ha z (clampBox k x))
    exact HSLipschitzCoeff.eq_horizon hs (r'.solves k) hST hnull
  filter_upwards [r.stable, r'.stable, ae_all_iff.mpr hc] with ω hs hs' hω
  obtain ⟨k, hk, hk'⟩ := (hs.and hs').exists
  intro t
  exact (hk _).trans ((hω k t).trans (hk' _).symm)

end HSLocalCoeff.Realization
end
end MindFormal.GroupsWorld
