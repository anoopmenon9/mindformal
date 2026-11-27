import MindFormal.Tools.A709SequenceResponse.Response
import MindFormal.Run.A630GameLearning.Response
import MindFormal.Run.A630GameLearning.Sequential

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A709SequenceResponse
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter Topology KernelPoisson
open A678NativeRoles A630GameLearning.Sequential
open scoped NNReal

variable {Ω A J X L 𝒱 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace L] [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [SeminormedAddCommGroup 𝒱] [NormedSpace ℝ 𝒱]

/-- The free flag is the declared measurable flag of the actual complete
native record. It does not filter or restart any physical dynamics. -/
def freeSet (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X)) : Set (OfferRecord A N n V Λ Unit) :=
  p.free ⁻¹' {true}

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem freeSet_measurable (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X)) : MeasurableSet (freeSet p) :=
  (measurableSet_singleton true).preimage p.free_measurable

variable (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p q : Protocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))

def freeRow : X → ℝ := eventRow (p.kernel E) (freeSet p)

/-- The same declared path event may be decoded from either full record.
The complete records retain failed/invalid/early/absent acts, infinite
waits, elapsed time, all native inputs and every intermediate move. -/
def pathRow (path : OfferRecord A N n V Λ Unit → L) (D : Set L) : X → ℝ :=
  eventRow (p.kernel E) (freeSet p ∩ path ⁻¹' D)

theorem freeRow_measurable : Measurable (freeRow E p) :=
  eventRow_measurable _ (freeSet_measurable p)

theorem pathRow_measurable {path : OfferRecord A N n V Λ Unit → L}
    (hpath : Measurable path) {D : Set L} (hD : MeasurableSet D) :
    Measurable (pathRow E p path D) :=
  eventRow_measurable _ ((freeSet_measurable p).inter (hD.preimage hpath))

theorem freeRow_bound (x : X) : ‖freeRow E p x‖ ≤ 1 := eventRow_bound _ _ x

omit [MeasurableSpace L] in
theorem pathRow_bound (path : OfferRecord A N n V Λ Unit → L) (D : Set L) (x : X) :
    ‖pathRow E p path D x‖ ≤ 1 := eventRow_bound _ _ x

/-- The complete result, instantiated at the two computed native marked
encounter kernels and their actual retained-state marginals. The output
includes the derived norm-final-term limit, centered finite iterates,
kernel-domain integrability, Poisson identity on the primed support,
integrable full numerator, response and all three sign alternatives.
This is a conclusion, not an input certificate. -/
def NativeResponse (π ρ : Measure X)
    (path path' : OfferRecord A N n V Λ Unit → L) (D : Set L)
    (read : 𝒱 →ₗ[ℝ] (X → ℝ)) (u : ℕ → 𝒱) (H : 𝒱) : Prop :=
  let P := p.transition E
  let Q := q.transition E'
  let G := pathRow E p path D
  let G' := pathRow E' q path' D
  let w := freeRow E p
  let w' := freeRow E' q
  let r := freeRatio π G w
  let num := ∫ x, responseRead P Q G G' w w' r (read H) x ∂ρ
  Tendsto u atTop (𝓝 0) ∧
    (∀ j, (∫ x, read (u j) x ∂π) = 0) ∧
    (∀ᵐ x ∂ρ, Integrable (read H) (P x)) ∧
    Integrable (fun x ↦ ∫ y, read H y ∂P x) ρ ∧
    ((fun x ↦ read H x - ∫ y, read H y ∂P x) =ᵐ[ρ] fun x ↦ G x - r * w x) ∧
    Integrable (responseRead P Q G G' w w' r (read H)) ρ ∧
    freeRatio ρ G' w' - r = num / (∫ x, w' x ∂ρ) ∧
    (0 < freeRatio ρ G' w' - r ↔ 0 < num) ∧
    (freeRatio ρ G' w' - r = 0 ↔ num = 0) ∧
    (freeRatio ρ G' w' - r < 0 ↔ num < 0)

/-- Universal native instantiation of the compatible-norm argument.
The source supplies the two complete encounters, invariant laws, positive
free masses, norm convergence and actual operation/expectation holds.
No duration, ergodicity, reset, independent population, minorization,
derivative or frozen writer is added. -/
theorem native_response (π ρ : Measure X)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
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
    NativeResponse E E' p q π ρ path path' D read u H := by
  exact response_of_norm_limit (p.transition E) (q.transition E') π ρ hp hq
    (pathRow E p path D) (pathRow E' q path' D) (freeRow E p) (freeRow E' q)
    (pathRow_measurable E p hpath hD) (pathRow_measurable E' q hpath' hD)
    (freeRow_measurable E p) (freeRow_measurable E' q)
    (pathRow_bound E p path D) (pathRow_bound E' q path' D)
    (freeRow_bound E p) (freeRow_bound E' q) pos pos' read u H hu hs hc hH

end
end MindFormal.A709SequenceResponse
