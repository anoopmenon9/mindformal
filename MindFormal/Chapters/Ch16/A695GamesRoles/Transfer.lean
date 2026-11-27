import MindTag
import MindFormal.Run.A695GamesRoles.Transfer

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 19.18.4, IG1.5, L697. Every supplied native group and complete finite
comparison certificate. The certificate charges the entire drift, initial
error, original difference-row bracket, enclosure and all native races;
actual labels and a measurable good event are conclusions. Both focus and
act clocks, their releases, pulses, and returned-input perturbations are
retained. The full history TV bound transfers every finite response event;
completion conditioning pays the printed 2/d bill. Continuous timestamps
are controlled by the race windows, never equated in TV. There is no
stationary or infinite-time extrapolation and no new independence premise. -/
@[clause "19.18" 4]
theorem result_19_18_4_L697 (floor : FloorOnly E) {H : ℝ≥0}
    (D : FiniteComparison E H) : D.HistoryTransfer := D.history_transfer floor

/-- 19.20.6, IG1.5 applied to the whole finite game/feedback history,
L697. The same original-ground certificate transfers the pass, stop and
node-visit events, retaining their coupled history. Every conditional node
read pays 2 epsilon/d for both actual positive node masses. The installed
moving-writer and original-row acquisition laws remain part of the result;
no cooperating partner, complete return, successful native race or centered
innovation is postulated in place of those certificate premises. -/
@[clause "19.20" 6]
theorem result_19_20_6_L697 (floor : FloorOnly E) {H : ℝ≥0}
    (D : FiniteComparison E H) : D.HistoryTransfer := D.history_transfer floor

end
end MindFormal.A695GamesRoles
