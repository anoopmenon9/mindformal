import MindFormal.Run.A699Shared.NativeMeanBarriers
import MindFormal.Tools.A699Shared.OUMeanRates
import MindFormal.Tools.A699Shared.OULogRate
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The SI6 liminf/limsup inequalities for a family of actual complete
experiments. The rate and start are fixed while noise tends to zero;
all other coefficients and native histories may vary. Every member pays
the complete all-future pre-hit enclosure and retains its original finite
Brownian row. No finite-time successful event is extrapolated to a mean. -/
theorem native_mean_rates
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (ν lo hi α x₀ : ℝ) (hν : 0 < ν)
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi < α) (hx₀ : 0 ≤ x₀) (hxα : x₀ < α)
    (hrate : ∀ χ, 0 < χ → ((E χ).observed.member a).activity.ν = ν)
    (hn : ∀ χ, 0 < χ → ∀ᵐ ω ∂μ, ∀ t, (∑' j, (((E χ).observed.member a).amplitude
      ((E χ).observed.path a t ω, (E χ).observed.input t ω a, (E χ).observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hfloor : ∀ χ, 0 < χ → ((E χ).normal.range a).lower (.inr (.inl i)) = some 0)
    (hcap : ∀ χ, 0 < χ → ((E χ).normal.range a).upper (.inr (.inl i)) = none)
    (h0 : ∀ χ, 0 < χ → ∀ᵐ ω ∂μ, activity (E χ).observed a 0 ω i = x₀)
    (hT : ∀ χ, 0 < χ → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity (E χ).observed a s ω i) α ω →
      lo ≤ target (E χ).observed a t ω i ∧ target (E χ).observed a t ω i ≤ hi) :
    let m := fun χ ↦ ∫ ω, ENNReal.toReal
      (levelHit (fun s ω ↦ activity (E χ).observed a s ω i) α ω) ∂μ
    ν * (α - hi) ^ 2 ≤ liminf (fun χ : ℝ ↦ χ ^ 2 * Real.log (m χ)) (𝓝[>] 0) ∧
    liminf (fun χ : ℝ ↦ χ ^ 2 * Real.log (m χ)) (𝓝[>] 0) ≤
      limsup (fun χ : ℝ ↦ χ ^ 2 * Real.log (m χ)) (𝓝[>] 0) ∧
    limsup (fun χ : ℝ ↦ χ ^ 2 * Real.log (m χ)) (𝓝[>] 0) ≤ ν * (α - lo) ^ 2 := by
  intro m
  apply ouMeanPotential_rate_barriers hν hlo hlohi hhi hx₀ hxα m
  filter_upwards [self_mem_nhdsWithin] with χ hχ
  have hχp : 0 < χ := hχ
  have hb := native_mean_barriers (E χ) a i hχp (hn χ hχp)
    (hfloor χ hχp) (hcap χ hχp) lo hi α x₀ hx₀ hxα.le (h0 χ hχp) (hT χ hχp)
  simpa only [hrate χ hχp] using And.intro hb.2.2.2.2.1 hb.2.2.2.2.2

end
end MindFormal.A699Shared
