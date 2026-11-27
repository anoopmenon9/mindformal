import MindFormal.Run.A876FoundationsRepair.Covariance
import MindTag
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration Set
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 02.7.3: the actual full II/D4 covariance, also valid for III. Taking
τ=∞ gives the full deterministic horizon; τ≤H gives arbitrary bounded
stopping. The requested stopped loadings and drifts retain their necessary
second moments. Every original source product and both mixed covariances
remain. Admission gives zero trace loading; the only reflected coordinate
is activity, which is excluded from this unreflected increment formula. -/
@[clause "02.7" 3]
theorem result_02_7_3_L877
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (c d : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hc : CompanionFoundations.Unreflected c) (hd : CompanionFoundations.Unreflected d)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (H : ℝ≥0)
    (hΓc : ∀ j, MemLp (fun z ↦ stoppedLoading E a c τ z j) 2 (predMeasure ℱ μ H))
    (hΓd : ∀ j, MemLp (fun z ↦ stoppedLoading E a d τ z j) 2 (predMeasure ℱ μ H))
    (hIc : MemLp (actualDrift E a c τ H) 2 μ)
    (hId : MemLp (actualDrift E a d τ H) 2 μ) :
    cov[actualIncrement E a c τ H, actualIncrement E a d τ H; μ] =
      cov[actualDrift E a c τ H, actualDrift E a d τ H; μ] +
      (∫ ω, (∫ s in Ioc 0 (stopTime (τ ω) H),
        ∑' j, actualLoading E a c (s, ω) j * actualLoading E a d (s, ω) j ∂timeMeasure) ∂μ) +
      cov[actualDrift E a c τ H, actualInnovation E a d τ H; μ] +
      cov[actualInnovation E a c τ H, actualDrift E a d τ H; μ] :=
  native_covariance E floor a c d hc hd τ hτ H hΓc hΓd hIc hId

end
end MindFormal.A876FoundationsRepair
