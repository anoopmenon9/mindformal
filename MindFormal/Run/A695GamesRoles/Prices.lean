import MindFormal.Run.A678NativeRoles.Performance
import MindFormal.Run.A678NativeRoles.PriceVariance
import MindFormal.Tools.A630GameLearning.Sampling

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeRoles A617Market MarketComparisonMath
open scoped NNReal BigOperators

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))

theorem protocol_marginal : p.kernel E ∘ₘ μ.map p.enter = μ.map (actualRecord E p) := by
  rw [← Measure.snd_compProd, p.actual_joint E]
  change (μ.map (fun ω ↦ (p.enter ω, actualRecord E p ω))).snd = _
  exact Measure.snd_map_prodMk p.enter_measurable (actualRecord_measurable E p)

def priceMass {K : ℕ} (π : Measure X) [IsProbabilityMeasure π]
    (paid : OfferRecord A N n V Λ Unit → Option (Fin K)) (hp : Measurable paid) :
    MarkedMass (Option (Fin K)) := MarkedMass.ofLaw (p.kernel E ∘ₘ π) paid hp

theorem priceMass_actual {K : ℕ}
    (paid : OfferRecord A N n V Λ Unit → Option (Fin K)) (hp : Measurable paid) :
    (priceMass E p (μ.map p.enter) paid hp).mass =
      (MarkedMass.ofLaw μ (paid ∘ actualRecord E p)
        (hp.comp (actualRecord_measurable E p))).mass := by
  funext z
  change (p.kernel E ∘ₘ μ.map p.enter).real (paid ⁻¹' {z}) =
    μ.real ((paid ∘ actualRecord E p) ⁻¹' {z})
  rw [protocol_marginal E p]
  exact map_measureReal_apply (actualRecord_measurable E p) (hp (measurableSet_singleton z))

/-- The full retained occupation is supplied invariant for this native
encounter transition. Accepted masses are computed from its actual kernel,
not from posted prices or an independently chosen purchase distribution. -/
theorem stationary_dispersion {K : ℕ} (π : Measure X) [IsProbabilityMeasure π]
    (occupation : p.transition E ∘ₘ π = π)
    (paid : OfferRecord A N n V Λ Unit → Option (Fin K)) (hp : Measurable paid)
    (grid : Fin K → ℝ)
    (positive : 0 < ∑ k, (priceMass E p π paid hp).mass (some k)) :
    p.transition E ∘ₘ π = π ∧
      (0 < priceVariance
        (acceptedProbability (fun k ↦ (priceMass E p π paid hp).mass (some k))) grid ↔
        ∃ i j, grid i < grid j ∧
          0 < (priceMass E p π paid hp).mass (some i) *
            (priceMass E p π paid hp).mass (some j)) := by
  exact ⟨occupation, accepted_variance_positive_iff _ _
    (fun k ↦ (priceMass E p π paid hp).nonnegative _) positive⟩

/-- Additional ergodicity is a hold on the actual stationary encounter
shift. Both frequencies count the same finite trade instrument, including
refusal/no trade in its parent law. No histogram limit follows from
invariance alone. -/
theorem accepted_histogram {next : Ω → Ω} (ergodic : Ergodic next μ)
    (free event : Set (OfferRecord A N n V Λ Unit))
    (hf : MeasurableSet free) (he : MeasurableSet event)
    (positive : 0 < (p.kernel E ∘ₘ μ.map p.enter).real free) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun k ↦
      birkhoffAverage ℝ next (((actualRecord E p) ⁻¹' (free ∩ event)).indicator
        (1 : Ω → ℝ)) k ω /
      birkhoffAverage ℝ next (((actualRecord E p) ⁻¹' free).indicator
        (1 : Ω → ℝ)) k ω) Filter.atTop
      (nhds ((cond (p.kernel E ∘ₘ μ.map p.enter) free).real event)) := by
  have hpos : 0 < μ.real ((actualRecord E p) ⁻¹' free) := by
    rwa [protocol_marginal E p, map_measureReal_apply (actualRecord_measurable E p) hf] at positive
  have h := A630GameLearning.Sequential.empirical ergodic
    ((actualRecord E p) ⁻¹' free) ((actualRecord E p) ⁻¹' event)
    (actualRecord_measurable E p hf) (actualRecord_measurable E p he) hpos
  have hr : (cond (p.kernel E ∘ₘ μ.map p.enter) free).real event =
      μ.real ((actualRecord E p) ⁻¹' (free ∩ event)) /
        μ.real ((actualRecord E p) ⁻¹' free) := by
    rw [A640Standards.KernelError.conditional_real _ _ _ hf, protocol_marginal E p,
      map_measureReal_apply (actualRecord_measurable E p) (hf.inter he),
      map_measureReal_apply (actualRecord_measurable E p) hf]
  simpa only [hr, preimage_inter] using h

end
end MindFormal.A695GamesRoles
