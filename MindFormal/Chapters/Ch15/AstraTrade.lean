import MindFormal.Run.AstraTrade.Template
import MindTag
set_option linter.style.header false

namespace MindFormal.AstraTrade
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N P : ℕ}
  {C n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 18.12.1, PM2's finite protected-comparison route, under A602.
P: E is the GIVEN complete native experiment, with its original Brownian
sources, heterogeneous admitted traders and complete causal world.
T.sourceFinite records the required finiteness of the original source type.
Fin N enumerates the traders in increasing reference rank; it imposes no
homogeneity on their minds. T.floor is the ordinary activity floor at zero,
with no upper activity face and no W/v boundary. T.protocol supplies one
unit-capacity good, its actual initial owners and nonnegative cash, a finite
nonnegative represented price grid, fixed complete pair/price sweeps and
nonoverlapping finite deadlines within its horizon. T.endpoint is computed
by the actual first eligible V acts, ownership, capacity and funds. Missing,
refused and infeasible offers remain unexecuted in the complete records.
E: R is the fixed distinct nonnegative reference cutoff order. The grid
avoids its cutoffs and covers every strict agreement interval. hc is the
printed uniform comparison/affordability certificate on the actual incoming
histories through the finite route: each first eligible native V act implements
its tested strict comparison, with timeouts and refusals counted as nonacceptance,
and affordability is checked after every earlier payment. This is the printed
protected-comparison hypothesis, not a favorable score at an arbitrary time.
The shared race adapter proves it from actual release, qualification, ALL rivals
and before-first checks. No transfer, sweep progress or terminal owner is supplied.
U: none. The preserved comparisons and supplied complete experiment are
the Claim's hypotheses, not existential obligations or granted proof steps.
Conclusion: finitely many complete sweeps reach exactly the top K holders,
where K is the conserved initial number of units; the endpoint uses at most
K(N-K) sweeps, proved internally by the finite rank argument. Its cash and
inventory remain feasible and conserved. This clause asserts a finite
protected endpoint, not an absorbing allocation under perpetual noise, a
clearing price, a gross-volume identity or an uncharged probability bound.
Full gain, both relation writers, vector values, traces, focus, native acts
and strict-past returns continue throughout; only comparison signs persist.
-/
@[clause "18.12" 1]
theorem result_18_12_1_L609
    (E : CompleteExperiment (A := Fin N) (N := C) (n := n) (V := V) (Λ := Λ) hB)
    (T : Template E P) (R : T.protocol.Reference) (ω : Ω)
    (hc : T.protocol.Certified (r := E.observed) R ω) :
    (∀ a, a ∈ (T.endpoint ω).owners ↔ N - T.protocol.initial.owners.card ≤ a.val) ∧
    (T.endpoint ω).owners.card = T.protocol.initial.owners.card ∧
    (∑ a, (T.endpoint ω).cash a) = ∑ a, T.protocol.initial.cash a ∧
    ∀ a, 0 ≤ (T.endpoint ω).cash a :=
  ⟨T.reaches R ω hc, T.conserved ω⟩

end
end MindFormal.AstraTrade
