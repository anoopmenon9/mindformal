import MindTag
import MindFormal.Run.A709SequenceResponse.Native

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A709SequenceResponse
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter Topology KernelPoisson
open A678NativeRoles
open scoped NNReal

/-- 19.31.12, SQ17.1; ORDER L710, repairing S704's scope rejection.
P: any finite population's two supplied complete, measurably well-posed
native encounter experiments, with all I–V/D4 writers, original Brownian
rows, zero-only activity reflection, signed unbounded W/v, causal returns,
pulses, clocks and predictive history retained. The two Protocols compute
the actual marked encounter kernels and retained-state marginals; path and
path' are declared measurable decoders of the same measurable path event D.
Invalid, early, absent and nonterminating records remain in those kernels.
H: the supplied invariant probabilities hp/hq, positive free masses pos/pos',
an arbitrary seminormed linear realization read of the actual kernel iterates
hu, convergence hs of their finite partial sums to H, the chosen norm's
actual kernel-operation limit compatibility hc, and the displayed limit
expectation hH under the primed law. An ordinary normed function space or
actual representatives carrying a quotient norm are both allowed. hc is
defined using actual conditional integrals on the primed support and
quantifies over every convergent sequence of their represented finite
kernel images; it supplies no chosen image limit or Poisson/response value.
A closed actual kernel graph suffices, but is not required. Point evaluation
need not be continuous. No uniform/absolute summability, global bound on H,
centered integral of H, mixing, ergodicity or duration hold is added.
Supplied steps: none. C: NativeResponse expands to the vanishing final norm
term, centered finite iterates, conditional and averaged kernel integrability,
the derived Poisson identity on the primed support, integrability of the
complete response numerator, the exact sequential-event response and its
positive/zero/negative numerator-sign equivalences. Direct event-row change,
eligibility-denominator change and (P'-P) applied to the SAME represented
norm limit are all retained. H is not identified with a pointwise tsum;
no equality merely π-almost everywhere is transported to π' without proof. -/
@[clause "19.31" 12]
theorem result_19_31_12_L710
    {Ω A J X L 𝒱 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace L] [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    [SeminormedAddCommGroup 𝒱] [NormedSpace ℝ 𝒱]
    (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (p q : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X))
    (π ρ : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hp : p.transition E ∘ₘ π = π) (hq : q.transition E' ∘ₘ ρ = ρ)
    (path path' : OfferRecord A N n V Λ Unit → L)
    (hpath : Measurable path) (hpath' : Measurable path')
    (D : Set L) (hD : MeasurableSet D)
    (pos : 0 < ∫ x, freeRow E p x ∂π) (pos' : 0 < ∫ x, freeRow E' q x ∂ρ)
    (read : 𝒱 →ₗ[ℝ] (X → ℝ)) (u : ℕ → 𝒱) (H : 𝒱)
    (hu : ∀ j, read (u j) = term (p.transition E)
      (fun x ↦ pathRow E p path D x -
        freeRatio π (pathRow E p path D) (freeRow E p) * freeRow E p x) j)
    (hs : Tendsto (partialSum u) atTop (𝓝 H))
    (hc : CompatibleLimit (p.transition E) ρ read u H)
    (hH : Integrable (read H) ρ) :
    NativeResponse E E' p q π ρ path path' D read u H :=
  native_response E E' p q π ρ hp hq path path' hpath hpath' D hD
    pos pos' read u H hu hs hc hH

end
end MindFormal.A709SequenceResponse
