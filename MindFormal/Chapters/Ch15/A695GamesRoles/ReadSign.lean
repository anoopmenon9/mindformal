import MindTag
import MindFormal.Run.A695GamesRoles.Survival

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection
open CountableScopeRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

set_option maxHeartbeats 800000 in
-- Elaborates the complete dependent finite family of original native rows.
/-- PM3's simultaneous read preservation at every stopped time through
the declared horizon. The entering gap, adverse complete finite-part bound
and original-row bracket cap are the supplied finite certificates. The
common good event and its union-bound price are derived on the actual
run. Localization changes no physical dynamics, and no positive native
read or martingale centering is assumed. -/
@[clause "18.13" 5]
theorem result_18_13_5_L697 {K : Type*} [Fintype K]
    (member : K → A)
    (b : (k : K) → CoordinateIndex (Fin (N (member k))) (n (member k))
      (V (member k)) (Λ (member k)) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (Δ drift allowance variance : K → ℝ)
    (ha : ∀ k, 0 < allowance k) (hv : ∀ k, 0 ≤ variance k)
    (gap : ∀ k, drift k + allowance k < Δ k)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {failure : ℝ}
    (mass : 1 - failure ≤ μ.real enclosure)
    (start : ∀ ω ∈ enclosure, ∀ k, Δ k ≤ read E (member k) (b k) 0 ω)
    (adverse : ∀ ω ∈ enclosure, ∀ k, ∀ t ≤ H,
      -drift k ≤ finitePart E (member k) (b k) H (stopTime (τ ω) t) ω)
    (energy : ∀ ω ∈ enclosure, ∀ k,
      stoppedBracket E (member k) (b k) H τ ω ≤ ENNReal.ofReal (variance k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (failure + ∑ k, rowPrice (allowance k) (variance k)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, ∀ t ≤ H,
        0 < read E (member k) (b k) (stopTime (τ ω) t) ω :=
  native_comparison_survival E member b H τ hτ Δ drift allowance variance ha hv gap enclosure hm mass start adverse energy

end
end MindFormal.A695GamesRoles
