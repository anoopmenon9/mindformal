import MindFormal.Run.A630MenuSearch.CompleteInput
import MindTag
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open scoped NNReal

/-- 11.12.2 / SB1 complete input rate. P: a given admitted native run
and its actual EquationWindow, with the finite original Brownian family.
H: the reference branch has the printed native coordinate ODE and AC
compositions; the classical stochastic branch has a C² drive and continuous
FV world between native mode/world events. Ordinary zero-floor range is
named for the floor specialization. C: the full reference/integrated rate,
both relation writers, all III components/horizons and D4 traces; the actual
de+dR+sum(x dW+W dx+d[W,x]) product identity; full value Hessian covariance,
original-source martingale/cross variation, genuine sum W dK, and literal
drive/pool event jumps. Artificial boxes are eventually removed on every
finite prefix. Nonsmooth drives keep their actual composition increments;
no classical Itô chain rule, completion, or global noise-centering premise
is imposed on that branch. These are rates and identities, not the sign of
each noisy increment or a reference/actual-mean identification. -/
@[clause "11.12" 2]
theorem result_11_12_2_L634
    {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
    {M n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A) (i : Fin (M a)) :
    CompleteInputRate E w a i := complete_input_rate E w a i

end
end MindFormal.A630MenuSearch
