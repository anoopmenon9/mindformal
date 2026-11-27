import MindFormal.Tools.GroupsWorld.InitialState
import MindFormal.Tools.GroupsWorld.SolutionPush
import MindFormal.Tools.GroupsWorld.RowStopping
import MindFormal.Tools.GroupsWorld.HilbertStoppedPaths
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false

/-! The original stopped equation of an installed cutoff solution.
This exposes its actual drift and original-source rows; the state path,
minimal floor push and stochastic integral are the constructed ones.
No enclosure or response conclusion is supplied as a hypothesis. -/
namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld
open scoped NNReal Topology
open ItoFiltration
attribute [local instance] Classical.propDecidable

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {T : ℝ≥0} {mask : I → Bool} {x₀ : Ω → I → ℝ}
  {c : HSLipschitzCoeff ℱ I J} {Z : ℝ≥0 → Ω → I → ℝ}

namespace CutoffEquation
variable (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)

def drift (τ : Ω → WithTop ℝ≥0) : ℝ≥0 × Ω → I → ℝ :=
  (stopSet τ).indicator (fun z ↦ c.drift z (hZ.integrand z))

def rows {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    I → OriginalRow ℱ μ T J :=
  fun i ↦ restrictRow T (stopSet τ) (measurableSet_stopSet hτ) (c.ampRows hZ.integrand i)

theorem drift_predictable {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    StronglyMeasurable[ℱ.predictable] (drift hZ τ) :=
  (c.stronglyMeasurable_drift (Lp.stronglyMeasurable hZ.integrand).measurable).indicator
    (measurableSet_stopSet hτ)

theorem drift_square {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    MemLp (drift hZ τ) 2 (predMeasure ℱ μ T) :=
  (c.memLp_drift hZ.integrand).indicator (measurableSet_stopSet hτ)

theorem native_coefficients {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ z ∂(predMeasure ℱ μ T),
      drift hZ τ z = (if z.1 ≤ τ z.2 then c.drift z (Z z.1 z.2) else 0) ∧
      ∀ i j, rows hZ hτ i j z =
        (if z.1 ≤ τ z.2 then c.amp z (Z z.1 z.2) i j else 0) := by
  filter_upwards [hZ.2.2.choose.coeFn_toLp, c.coeFn_ampRows hZ.integrand,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ((Lp.memLp (c.ampRows hZ.integrand i j)).indicator
        (measurableSet_stopSet hτ)).coeFn_toLp]
    with z hz hr hcut
  change hZ.integrand z = Z z.1 z.2 at hz
  constructor
  · simp only [drift, Set.indicator_apply, stopSet, Set.mem_ofPred_eq, hz]
  · intro i j
    rw [show rows hZ hτ i j z =
      (stopSet τ).indicator (fun z ↦ c.ampRows hZ.integrand i j z) z from hcut i j]
    simp only [Set.indicator_apply, stopSet, Set.mem_ofPred_eq, hr, hz]

theorem equation {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      Z (stopTime (τ ω) t) ω = x₀ ω + driftPath (drift hZ τ) T t ω +
        hZ.regulator (stopTime (τ ω) t) ω +
        fun i ↦ rowCont hB T (rows hZ hτ i) t ω := by
  filter_upwards [hZ.2.2.choose_spec, c.continuous_freePath hB x₀ hZ.integrand,
    ae_all_iff.mpr fun i ↦ rowCont_stopSet hB T (c.ampRows hZ.integrand i) hτ]
    with ω he hc hr t ht
  have hst : stopTime (τ ω) t ≤ T :=
    (WithTop.untopA_le (min_le_left _ _)).trans ht
  have heq := he (stopTime (τ ω) t)
  change Z (stopTime (τ ω) t) ω =
    c.solPath hB (.floor mask) x₀ hZ.integrand (stopTime (τ ω) t) ω at heq
  have hf : c.solPath hB (.floor mask) x₀ hZ.integrand (stopTime (τ ω) t) ω =
      c.freePath hB x₀ hZ.integrand (stopTime (τ ω) t) ω +
        hZ.regulator (stopTime (τ ω) t) ω := by
    funext i
    exact (reflectPath_floor_eq T mask hc _ i).trans
      (by rw [min_eq_left hst]; rfl)
  rw [heq, hf]
  dsimp only [HSLipschitzCoeff.freePath]
  rw [driftPath_stopTime]
  have hm : rowVector hB T (c.ampRows hZ.integrand) (stopTime (τ ω) t) ω =
      fun i ↦ rowCont hB T (rows hZ hτ i) t ω :=
    funext fun i ↦ (hr i t).symm
  rw [hm]
  dsimp only [drift]
  abel

theorem coefficients_time {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 T)),
      drift hZ τ (t, ω) = (if (t : WithTop ℝ≥0) ≤ τ ω then c.drift (t, ω) (Z t ω) else 0) ∧
      ∀ i j, rows hZ hτ i j (t, ω) =
        (if (t : WithTop ℝ≥0) ≤ τ ω then c.amp (t, ω) (Z t ω) i j else 0) := by
  have hz : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hZ.2.1
      (fun ω _ ↦ (hZ.1 ω).continuousWithinAt)
  have hd := (c.stronglyMeasurable_drift hz.measurable).indicator (measurableSet_stopSet hτ)
  have ha (i : I) (j : J) :=
    ((hilbertLoading_coordinate_continuous i j).comp_stronglyMeasurable
      (c.stronglyMeasurable_amp hz.measurable)).indicator (measurableSet_stopSet hτ)
  apply ae_ae_of_ae_predMeasure (ℱ := ℱ) _ (native_coefficients hZ hτ)
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hp : MeasurableSet {z : ℝ≥0 × Ω |
      drift hZ τ z = (stopSet τ).indicator (fun z ↦ c.drift z (Z z.1 z.2)) z ∧
      ∀ i j, rows hZ hτ i j z =
        (stopSet τ).indicator (fun z ↦ c.amp z (Z z.1 z.2) i j) z} := by
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact ((drift_predictable hZ hτ).measurableSet_eq_fun hd).inter
      (MeasurableSet.iInter fun i ↦ by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j ↦ (Lp.stronglyMeasurable (rows hZ hτ i j))
          |>.measurableSet_eq_fun (ha i j))
  simpa only [Set.indicator_apply, stopSet, Set.mem_ofPred_eq] using hp

end CutoffEquation

omit mΩ in
/-- Local agreement through a cutoff exit suffices to dominate the exit of
an already pasted continuous path on a bounded time interval. -/
theorem bounded_exit_le_of_agrees {X Z : ℝ≥0 → Ω → I → ℝ} {R H : ℝ≥0} {ω : Ω}
    (hx : Continuous fun t ↦ X t ω) (hc : Continuous fun t ↦ Z t ω)
    (he : ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ exitTime Z R ω → X t ω = Z t ω) :
    (stopTime (exitTime X R ω) H : WithTop ℝ≥0) ≤ exitTime Z R ω := by
  cases hτ : exitTime Z R ω with
  | top => exact le_top
  | coe t =>
    by_cases ht : t ≤ H
    · obtain ⟨s, hs, hn⟩ := (exitTime_le_iff hc t).mp (by rw [hτ])
      have heq := he s (hs.trans ht) (by rw [hτ]; exact_mod_cast hs)
      have hX : exitTime X R ω ≤ t :=
        (exitTime_le_iff hx t).mpr ⟨s, hs, by rw [heq]; exact hn⟩
      rw [coe_stopTime]
      exact (min_le_right _ _).trans hX
    · rw [coe_stopTime]
      exact (min_le_left _ _).trans (WithTop.coe_le_coe.mpr (le_of_not_ge ht))
end
end MindFormal.A617Judgment
