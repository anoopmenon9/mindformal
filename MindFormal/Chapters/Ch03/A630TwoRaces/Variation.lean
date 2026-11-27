import MindFormal.Run.A630TwoRaces.Variation
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 03.20.25. P: a complete admitted native experiment with its original
finite Brownian sources. H: the chosen mind has at least one content.
C: on one full-measure set, no nontrivial interval has a constant whole
state. General state-dependent loadings, both writers, all value coordinates,
traces, clocks, returns and the physical boundary push are retained. -/
@[clause "03.20" 25]
theorem result_03_20_25_L633
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (hN : 0 < N a) :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ≥0, u < v →
      ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a),
        ¬∀ t ∈ Icc u v, E.observed.path a t ω = s := by
  filter_upwards [native_no_flat_intervals E a ⟨0, hN⟩] with ω h u v huv s hs
  exact h u v huv fun t ht ↦ (hs t ht).trans (hs u ⟨le_rfl, huv.le⟩).symm

end
end MindFormal.A630TwoRaces
