import MindFormal.Run.A617Judgment.Certificate
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Finite CountableScopeRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- 15.9.34; L620. P: J12's primitive stream, entering enclosure, strict
activity/relation/value margins and the original stopped-bracket caps.
H: finitely many original Brownian sources, zero-floor activity and unbounded
signed II/III; no successful event, no exit, path or response is assumed.
C: one measurable event with the full joint failure bill and no artificial
exit through H, all D4 traces, all native writers and every original scalar
innovation bounded at every certified time. Zero brackets cost zero. The
activity margin two proved by F1 is stronger than the printed margin four.
The template constructs the event once; no independence or noise means enter. -/
@[clause "15.9" 34]
theorem result_15_9_34_L620 (P : Parameters E a H) (Q : Noise P) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P.stream ∧
      1 - Q.failure ≤ μ.real good ∧ ∀ ω ∈ good,
        (H : WithTop ℝ≥0) < P.stop ω ∧
        (∀ t ≤ H, InCorridorBox 0 P.X P.Xr P.W P.v (E.observed.path a t ω)) ∧
        ∀ c (t : ℝ≥0), t ≤ H →
          |CompleteProjection.coordinateInnovation E a c t ω| ≤ P.allowance c :=
  certificate_event P Q

end
end MindFormal.A617Judgment
