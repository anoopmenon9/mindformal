import MindFormal.Run.A695LearningValue.Descent
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A595Trade
open CountableScopeRepair CountableScopeRepair.CompleteProjection A641Awareness
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} (S : ObservableWindow E a)
  (F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hF : ContDiff ℝ 2 F)

/-- P: RC6.7 / 12.24.11. H: the supplied complete native experiment,
its printed finite stopped window and C² link observable, primitive
no-exit, dissipation, full experience-mismatch/covariance and original
noise budgets, with the printed strict probability margin. C: the actual
finite-horizon read strictly descends with probability at least
1 - εbox - ε. The covariance is the full shared original-row contraction;
the physical activity floor remains present and its coefficient vanishes
because the observable reads only links. No success event, Ito identity,
independent coordinate noise or desired descent is supplied. -/
@[clause "12.24" 11]
theorem result_12_24_11_L698 [Finite J]
    (floor : A674GeneralNoise.FloorOnly E) (hstruct : StructuralRead F)
    (hnull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[ℱ 0] U)
    (b : MindState (Fin (N a)) (n a) (V a) (Λ a) → Fin (N a) × Fin (N a) → ℝ)
    (good : Set Ω) {Jd Δ Q εbox ε : ℝ} (hQ : 0 ≤ Q) (he : ε ∈ Ioo (0 : ℝ) 1)
    (box : μ.real goodᶜ ≤ εbox)
    (noexit : ∀ ω ∈ good,
      ‖windowState E S.window a 0 ω‖ ≤ S.radius ∧
      (S.horizon : WithTop ℝ≥0) ≤ exitTime (windowState E S.window a) S.radius ω ∧
      S.horizon ≤ S.window.time ω)
    (hint : ∀ ω ∈ good,
      IntegrableOn (fun t ↦ linkDissipation F b (E.observed.path a t ω))
        (Ioc 0 S.horizon) timeMeasure ∧
      IntegrableOn (linkMismatch (E := E) F b · ω) (Ioc 0 S.horizon) timeMeasure)
    (dissipation : ∀ ω ∈ good, Jd ≤ ∫ t in Ioc 0 S.horizon,
      linkDissipation F b (E.observed.path a t ω) ∂timeMeasure)
    (correction : ∀ ω ∈ good,
      (∫ t in Ioc 0 S.horizon, linkMismatch (E := E) F b t ω ∂timeMeasure) + S.qv F ω ≤ Δ)
    (bracket : ∀ᵐ ω ∂μ,
      sourceEnergy S.horizon (descentRow S F hF) ω ≤ ENNReal.ofReal Q)
    (margin : Δ + Real.sqrt (2 * Q * Real.log (1 / ε)) < Jd) :
    1 - εbox - ε ≤ μ.real {ω |
      F (E.observed.path a S.horizon ω) < F (E.observed.path a 0 ω)} :=
  native_descent_probability S F hF floor hstruct hnull b good hQ he box
    noexit hint dissipation correction bracket margin

end
end MindFormal.A695LearningValue
