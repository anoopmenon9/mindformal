import MindTag
import MindFormal.Run.A630GameLearning.Response
import MindFormal.Run.A630GameLearning.Sequential

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld MindFormal.A630GameLearning.Sequential KernelPoisson
open A678NativeRoles A678NativeRoles.FinitePerformance
open scoped NNReal BigOperators

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 19.31.12, SQ17.1; L701. P: two complete native finite-sequence
instruments with the entire changing state/history retained, actual marked
path events and free flags; kernels and state transitions are computed from
the native runs. H: two invariant probabilities, positive free masses and
the printed summably bounded centered Poisson series. Supplied steps: none.
C: the derived bounded centered Poisson solution gives the exact event-share
response, retaining direct row, free-denominator and learned-state kernel
changes. No minorization, desired response, derivative or sign is assumed. -/
@[clause "19.31" 12]
theorem result_19_31_12_L701
    (p q : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
    (π ρ : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hp : p.transition E ∘ₘ π = π) (hq : q.transition E' ∘ₘ ρ = ρ)
    (free event free' event' : Set (OfferRecord A N n V Λ Unit))
    (hf : MeasurableSet free) (he : MeasurableSet event)
    (hf' : MeasurableSet free') (he' : MeasurableSet event')
    (pos : 0 < ∫ x, eventRow (p.kernel E) free x ∂π)
    (pos' : 0 < ∫ x, eventRow (q.kernel E') free' x ∂ρ)
    (b : ℕ → ℝ) (hs : Summable b)
    (bound : ∀ k x, ‖term (p.transition E)
      (fun y ↦ eventRow (p.kernel E) (free ∩ event) y -
        freeRatio π (eventRow (p.kernel E) (free ∩ event)) (eventRow (p.kernel E) free) *
          eventRow (p.kernel E) free y) k x‖ ≤ b k) :
    let G := eventRow (p.kernel E) (free ∩ event)
    let G' := eventRow (q.kernel E') (free' ∩ event')
    let w := eventRow (p.kernel E) free
    let w' := eventRow (q.kernel E') free'
    let r := freeRatio π G w
    let H := solution (p.transition E) (fun x ↦ G x - r * w x)
    Measurable H ∧ (∀ x, ‖H x‖ ≤ ∑' k, b k) ∧ (∫ x, H x ∂π) = 0 ∧
      (∀ x, H x - (∫ y, H y ∂p.transition E x) = G x - r * w x) ∧
      freeRatio ρ G' w' - r =
        (∫ x, G' x - G x - r * (w' x - w x) +
          ((∫ y, H y ∂q.transition E' x) - ∫ y, H y ∂p.transition E x) ∂ρ) /
            (∫ x, w' x ∂ρ) :=
  response (p.transition E) (q.transition E') π ρ hp hq _ _ _ _
    (eventRow_measurable _ (hf.inter he)) (eventRow_measurable _ (hf'.inter he'))
    (eventRow_measurable _ hf) (eventRow_measurable _ hf')
    (eventRow_bound _ _) (eventRow_bound _ _) (eventRow_bound _ _) (eventRow_bound _ _)
    pos pos' b hs bound

omit [MeasurableSpace X] in
/-- 19.31.13, SQ17.1; L701. P: two actual native finite-sequence edge
families on complete cumulative histories, and any bounded measurable full
terminal read. H: the printed finite depth and common entering law. Supplied
steps: none. C: the full product difference, tested against any such read,
is a sum with one changed edge, the new prefix law and old suffix value.
The terminal zero-continuation term is explicit. No sign, fixed coefficient,
independence or desired product identity is supplied. -/
@[clause "19.31" 13]
theorem result_19_31_13_L701 {Pending History : Type*}
    [MeasurableSpace Pending] [MeasurableSpace History]
    (D D' : Interface Ω Pending History)
    (π : Measure (State (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (Pending := Pending) (History := History))) [IsProbabilityMeasure π]
    (f : Read (State (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
      (Pending := Pending) (History := History))) (d : ℕ) :
    (∫ x, f x ∂propagate (edge E' D') π d) - (∫ x, f x ∂propagate (edge E D) π d) =
      ∑ j ∈ Finset.range (d + 1), ∫ x,
        ((∫ y, value (edge E D) (terminalScore d f) (d + 1) (j + 1) y ∂edge E' D' j x) -
          (∫ y, value (edge E D) (terminalScore d f) (d + 1) (j + 1) y ∂edge E D j x))
        ∂propagate (edge E' D') π j :=
  edge_product (edge E D) (edge E' D') π f d

end
end MindFormal.A630GameLearning
