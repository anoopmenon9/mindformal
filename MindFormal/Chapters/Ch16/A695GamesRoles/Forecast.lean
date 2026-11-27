import MindTag
import MindFormal.Run.A695GamesRoles.Forecast

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeEncounter
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 19.17.2, MY1.1, L697. Every supplied complete native continuation,
declared whole-history probe, bounded calibrated forecast decoder, and
separately declared primary-return scoring instrument. The conditional
reply probability is computed from actual free records. The same probe
law cancels the Bernoulli variance; integration gives the exact accuracy
comparison. Actual linear primary returns retain their own native binding,
all positive cost components and all encounters, including preparation.
No score is asserted to order or maximize those returns. Positive free
mass is required only almost everywhere under the supplied probe. -/
@[clause "19.17" 2]
theorem result_19_17_2_L697
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : FloorOnly E) {Pending History Mark : Type*}
    [MeasurableSpace Pending] [MeasurableSpace History]
    [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
    (D : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark)) :
    CommonProbeLaw E D := common_probe_law E floor D

end
end MindFormal.A695GamesRoles
