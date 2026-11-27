import MindFormal.Tools.A783TwiceDynkin.CutStieltjes
import MindFormal.Tools.GroupsWorld.FiniteRowIto
import MindFormal.Tools.GroupsWorld.RowStopping
import MindFormal.Tools.GroupsWorld.ContinuousIdentification
import MindFormal.Tools.GroupsWorld.CovarianceDensity
import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false

/-! **Dynkin's identity on a window after a cut, for a reflected semimartingale.**

A finite-coordinate process with continuous paths is a start, plus a continuous finite-variation
part, plus the integrals of square-integrable predictable rows against the original Brownian
sources (`Semimartingale`). A window after the cut `c` up to a stopping time `τ` (`Window`) says
that on `[c, τ]` the process stays in a set `U`, its finite-variation part moves by the drift
integral `∫ β(X)` plus a push that is nondecreasing, zero off the floor coordinates and flat while
the floor coordinate is positive, and its loading has covariance `a(X)`. For a bounded C² read
with bounded first and second derivatives whose normal derivative vanishes where `U` meets a floor
face, Itô's formula applied to the process stopped at `τ` and to it stopped at `c`, and subtracted,
gives for every event `A` known at the cut

  `∫_A F(X_τ) − ∫_A F(X_c) = ∫_A ∫_{(c,τ]} (𝓛F)(X_r) dr`,

with `𝓛F = Σ β_i ∂_i F + ½ Σ a_ik ∂_ik F` (`gen`). The push term vanishes by the normal-derivative
condition; the stochastic term has zero mean on every event known at the cut. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration StieltjesParts
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Finite I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The second-order operator of window coefficients — drift `β`, covariance `a` — on a read. -/
def gen [Fintype I] [DecidableEq I] (β : (I → ℝ) → I → ℝ) (a : (I → ℝ) → I → I → ℝ)
    (F : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, stateFirst F x i * β x i + (1 / 2 : ℝ) * ∑ i, ∑ k, stateSecond F x i k * a x i k

/-- A finite-coordinate continuous semimartingale on the original sources up to a horizon. -/
structure Semimartingale (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) where
  X : ℝ≥0 → Ω → I → ℝ
  adapted : StronglyAdapted ℱ X
  continuous : ∀ ω, Continuous fun s ↦ X s ω
  start : Ω → I → ℝ
  start_measurable : Measurable start
  fv : I → ℝ≥0 → Ω → ℝ
  fv_adapted : ∀ i, StronglyAdapted ℱ (fv i)
  fv_continuous : ∀ i ω, Continuous fun s ↦ fv i s ω
  fv_bv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ fv i s ω) (Icc 0 T)
  rows : I → OriginalRow ℱ μ T J
  decomposition : ∀ᵐ ω ∂μ, ∀ s i, X s ω i = start ω i + fv i s ω + rowCont hB T (rows i) s ω

variable {hB : BrownianFiltration μ ℱ B} {T : ℝ≥0}

/-- A window of the semimartingale after the cut `c` up to the stopping time `τ`, in the set `U`,
with drift `β`, covariance `a` and floor push on the coordinates `floor`. -/
structure Window (S : Semimartingale (I := I) hB T) (c : ℝ≥0) (τ : Ω → ℝ≥0) (U : Set (I → ℝ))
    (β : (I → ℝ) → I → ℝ) (a : (I → ℝ) → I → I → ℝ) (floor : Set I) where
  stopping : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))
  cut_le : ∀ ω, c ≤ τ ω
  le_horizon : ∀ ω, τ ω ≤ T
  push : I → ℝ≥0 → Ω → ℝ
  push_continuous : ∀ i ω, Continuous fun s ↦ push i s ω
  local_ae : ∀ᵐ ω ∂μ,
    (c < τ ω → ∀ s, c ≤ s → s ≤ τ ω → S.X s ω ∈ U) ∧
    (∀ i s, c ≤ s → s ≤ τ ω → S.fv i s ω - S.fv i c ω =
      (∫ r in Ioc c s, β (S.X r ω) i ∂timeMeasure) + (push i s ω - push i c ω)) ∧
    (∀ i, MonotoneOn (fun s ↦ push i s ω) (Icc c (τ ω))) ∧
    (∀ i ∉ floor, ∀ s, c ≤ s → s ≤ τ ω → push i s ω = push i c ω) ∧
    (∀ i ∈ floor, ∀ u v, c ≤ u → u ≤ v → v ≤ τ ω → (∀ r ∈ Icc u v, 0 < S.X r ω i) →
      push i u ω = push i v ω)
  cov : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), c < s → s ≤ τ ω → ∀ i k,
    rowCovDensity (S.rows i) (S.rows k) (s, ω) = a (S.X s ω) i k

omit mΩ in
theorem stopped_apply {E : Type*} (u : ℝ≥0 → Ω → E) (τ : Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    stoppedProcess u (fun ω ↦ (τ ω : WithTop ℝ≥0)) s ω = u (min s (τ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min]
  rfl

/-- The process stopped at a stopping time, as a semimartingale on the same horizon. -/
theorem stopped_decomposition (S : Semimartingale (I := I) hB T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, ∀ s i, S.X (min s (τ ω)) ω i = S.start ω i + S.fv i (min s (τ ω)) ω +
      rowCont hB T (restrictRow T (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)))
        (measurableSet_stopSet hτ) (S.rows i)) s ω := by
  filter_upwards [S.decomposition, ae_all_iff.mpr fun i ↦ rowCont_stopSet hB T (S.rows i) hτ]
    with ω hd hs s i
  rw [hd, hs i s, stopped_apply]

omit [Countable J] in
theorem stopped_adapted (S : Semimartingale (I := I) hB T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    StronglyAdapted ℱ (fun s ω ↦ S.X (min s (τ ω)) ω) := by
  have h := S.adapted.stoppedProcess S.continuous hτ
  intro s
  convert h s using 1
  funext ω
  rw [stopped_apply]

omit [Finite I] [Countable J] in
theorem stopped_continuous (S : Semimartingale (I := I) hB T) (τ : Ω → ℝ≥0) (ω : Ω) :
    Continuous fun s ↦ S.X (min s (τ ω)) ω :=
  (S.continuous ω).comp (continuous_id.min continuous_const)

omit [Countable J] in
theorem stopped_predictable (S : Semimartingale (I := I) hB T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStronglyPredictable ℱ (fun s ω ↦ S.X (min s (τ ω)) ω) :=
  (stopped_adapted S hτ).isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (stopped_continuous S τ ω).continuousWithinAt

omit [Finite I] [Countable J] in
theorem stopped_fv_measurable (S : Semimartingale (I := I) hB T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (i : I) (s : ℝ≥0) :
    Measurable fun ω ↦ S.fv i (min s (τ ω)) ω := by
  have h := ((S.fv_adapted i).stoppedProcess (S.fv_continuous i) hτ s).measurable.mono
    (ℱ.le s) le_rfl
  convert h using 1
  funext ω
  rw [stopped_apply]

omit [Finite I] [Countable J] in
theorem stopped_fv_bv (S : Semimartingale (I := I) hB T) (τ : Ω → ℝ≥0) (i : I) :
    ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ S.fv i (min s (τ ω)) ω) (Icc 0 T) := by
  filter_upwards [S.fv_bv i] with ω hω
  refine ne_top_of_le_ne_top hω (le_trans ?_ (eVariationOn.mono _ (Icc_subset_Icc le_rfl le_rfl)))
  have hmap : MapsTo (fun s : ℝ≥0 ↦ min s (min (τ ω) T)) (Icc 0 T) (Icc 0 T) :=
    fun s _ ↦ ⟨bot_le, (min_le_right _ _).trans (min_le_right _ _)⟩
  have heq : EqOn (fun s ↦ S.fv i (min s (τ ω)) ω)
      ((fun s ↦ S.fv i s ω) ∘ fun s ↦ min s (min (τ ω) T)) (Icc 0 T) := by
    intro s hs
    simp only [Function.comp]
    congr 1
    rcases le_total (τ ω) T with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_left hs.2, min_eq_left (hs.2.trans h)]
  rw [eVariationOn.congr heq]
  exact eVariationOn.comp_le_of_monotoneOn _ _ (fun _ _ _ _ hab ↦ min_le_min_right _ hab) hmap

/-- The rows stopped at a stopping time. -/
def stopRows (S : Semimartingale (I := I) hB T) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) : I → OriginalRow ℱ μ T J :=
  fun i ↦ restrictRow T (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))) (measurableSet_stopSet hτ)
    (S.rows i)

/-- Itô's formula for the process stopped at a stopping time `τ ≤ T`. -/
theorem stopped_ito [Fintype I] [DecidableEq I] (S : Semimartingale (I := I) hB T) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {C₁ : ℝ} (hC₁ : ∀ x i, |stateFirst F x i| ≤ C₁) :
    ∀ᵐ ω ∂μ, F (S.X (τ ω) ω) - F (S.X 0 ω) =
      finiteStieltjes F (fun s ↦ S.X (min s (τ ω)) ω) (fun s i ↦ S.fv i (min s (τ ω)) ω) T +
        finiteStochasticTerm hB T hF (stopped_predictable S hτ) (fun i _ _ ↦ hC₁ _ i)
          (stopRows S τ hτ) ω +
        (1 / 2 : ℝ) * finiteCovarianceTerm F T (stopRows S τ hτ)
          (fun s ω ↦ S.X (min s (τ ω)) ω) ω := by
  have h := finiteRowIto_boundedGradient hB hF T _ S.start
    (fun i s ω ↦ S.fv i (min s (τ ω)) ω) (fun s ω ↦ S.X (min s (τ ω)) ω)
    (by filter_upwards [stopped_decomposition S hτ] with ω hω s i using hω s i)
    S.start_measurable (stopped_fv_measurable S hτ)
    (fun i ↦ .of_forall fun ω ↦ ((S.fv_continuous i ω).comp
      (continuous_id.min continuous_const)).continuousOn)
    (fun i ↦ stopped_fv_bv S τ i) (stopped_predictable S hτ)
    (.of_forall (stopped_continuous S τ)) (fun i _ _ ↦ hC₁ _ i)
  filter_upwards [h] with ω hω
  have h0 : min (0 : ℝ≥0) (τ ω) = 0 := min_eq_left bot_le
  simp only [min_eq_right (hτT ω), h0] at hω
  exact hω

end
end MindFormal.A783TwiceDynkin
