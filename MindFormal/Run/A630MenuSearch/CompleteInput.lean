import MindFormal.Run.A630MenuSearch.ReferenceComplete
import MindFormal.Run.A630MenuSearch.SmoothActual
import MindFormal.Run.A630MenuSearch.NativeSources
import MindFormal.Run.A630MenuSearch.NativeFloor
import MindFormal.Run.GivenHistoryDynamics.Trace
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration StochasticCalculus
open GivenCompleteHistory
open scoped NNReal BigOperators Topology
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A) (i : Fin (M a))

/-- SB1 on the given native run. The product identity needs no smooth
world or drive. The classical Itô branch uses its printed continuous FV
world and C² drive; jumps use the exact event ledger instead. No physical
state cap, centered innovation or completed filtration is assumed. -/
structure CompleteInputRate : Prop where
  reference : ReferenceInputRate (N := M a) (n := n a) (T := V a) (Λ := Λ a)
  product : ∀ (R : ℝ≥0),
    NativeProductLaw E w a i R
  actual : ActualInputLaw E w a i
  smooth : ∀ (hc : ∀ ω, Continuous (fun t ↦ windowInput E w a i t ω))
    (_hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ windowInput E w a i t ω) (Icc 0 H))
    {q : ℝ} (_hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift q))
    (R : ℝ≥0),
    NativeSmoothLaw E w a i hc _hD R
  smoothActual : ∀ (hc : ∀ ω, Continuous (fun t ↦ windowInput E w a i t ω))
    (_hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ windowInput E w a i t ω) (Icc 0 H))
    {q : ℝ} (_hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift q))
    (_hq : ∀ᵐ ω ∂μ, ∀ t,
      E.observed.rawMode (min (min t H) (w.time ω)) ω a i = q),
    NativeSmoothActualLaw E w a i hc _hD
  smoothRead : ∀ (_hc : ∀ᵐ ω ∂μ, Continuous (fun t ↦ windowInput E w a i t ω))
    {q : ℝ} (_hq : ∀ᵐ ω ∂μ, ∀ t,
      E.observed.rawMode (min (min t H) (w.time ω)) ω a i = q),
    ∀ᵐ ω ∂μ, ∀ t,
      augmentedRead a i (E.observed.member a).drift q (augmentedState E w a i t ω) =
        windowRaw E w a i t ω
  gradient : ∀ (t : ℝ≥0) (ω : Ω)
    (_hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift
      (E.observed.rawMode t ω a i))) (j : J),
    fderiv ℝ (smoothInput (E.observed.member a).drift
      (E.observed.rawMode t ω a i) i) (nativeAugState E a i t ω) (nativeSource E a t ω j) =
      (∑ b, ∑ τ, stateFirst (driveBranch (E.observed.member a).drift
          (E.observed.rawMode t ω a i)) (driveProjection i (nativeAugState E a i t ω))
          (some (b,τ))*nativeSource E a t ω j (some (.inr (.inr (.inl (i,b,τ))))))+
      ∑ d, (mindRelation (E.observed.path a t ω) i d*
        nativeSource E a t ω j (activityCoord d)+
        mindActivity (E.observed.path a t ω) d*nativeSource E a t ω j (relationCoord i d))
  covariance : ∀ (t : ℝ≥0) (ω : Ω)
    (_hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift
      (E.observed.rawMode t ω a i))),
    (1/2:ℝ)*(∑ c, ∑ c', stateSecond (smoothInput (E.observed.member a).drift
      (E.observed.rawMode t ω a i) i) (nativeAugState E a i t ω) c c'*
        (∑ j, nativeSource E a t ω j c*nativeSource E a t ω j c')) =
      (1/2:ℝ)*(∑ j, ∑ b, ∑ τ, ∑ b', ∑ τ',
        stateSecond (driveBranch (E.observed.member a).drift (E.observed.rawMode t ω a i))
          (driveProjection i (nativeAugState E a i t ω)) (some (b,τ)) (some (b',τ'))*
          nativeSource E a t ω j (some (.inr (.inr (.inl (i,b,τ)))))*
          nativeSource E a t ω j (some (.inr (.inr (.inl (i,b',τ'))))))+
      ∑ d, ∑ j, nativeSource E a t ω j (relationCoord i d)*
        nativeSource E a t ω j (activityCoord d)
  cross : ∀ (d : Fin (M a)),
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
    t ≤ w.time ω → rowCovDensity (w.rows a (.inl (i,d))) (w.rows a (.inr (.inl d))) (t,ω) =
      ∑ j, nativeSource E a t ω j (relationCoord i d)*nativeSource E a t ω j (activityCoord d)
  bracket : ∀ (R : ℝ≥0) (j : Fin (M a)) (t : ℝ≥0),
    TendstoInMeasure μ
      (fun k ↦ quadraticCovariationApprox
        (rowCont hB H (productRow E w a R (.inl (i,j))))
        (rowCont hB H (productRow E w a R (.inr (.inl j)))) t (k+1))
      Filter.atTop (rowCovPath (productRow E w a R (.inl (i,j)))
        (productRow E w a R (.inr (.inl j))) t)
  floor : ∀ (_hl : ∀ c, (E.normal.range a).lower c = if mindFloor c then some 0 else none)
    (_hu : ∀ c, (E.normal.range a).upper c = none)
    {q : ℝ} (_hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift q)),
    ∀ᵐ ω ∂μ, finiteStieltjes (smoothInput (E.observed.member a).drift q i)
      (fun t ↦ augmentedState E w a i t ω) (fun t ↦ liftState 0 (windowPush E w a t ω)) H =
      ∑ d, StieltjesParts.localIntegral H
        (fun t ↦ mindActivity (windowPush E w a t ω) d)
        (fun t ↦ mindRelation (A595Trade.windowState E w a t ω) i d)
  coverage : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ,
    T ≤ (E.equations.window k).time ω ∧ ∀ t ≤ T,
      A595Trade.windowState E (E.equations.window k) a t ω = E.observed.path a t ω
  traces : ∀ᵐ ω ∂μ, ∀ a (j : Fin (M a)) (l : Λ a) (t : ℝ≥0),
    mindTrace (E.observed.path a t ω) j l =
      Real.exp (-(E.observed.member a).rate l * t) *
        mindTrace (E.observed.path a 0 ω) j l +
      (E.observed.member a).rate l * ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(E.observed.member a).rate l * ((t : ℝ)-s)) *
          mindActivity (state E.observed a ω s) j

theorem complete_input_rate : CompleteInputRate E w a i where
  reference := reference_input_complete
  product := native_product_ito E w a i
  actual := actual_input_product E w a i
  smooth := native_smooth_ito E w a i
  smoothActual := native_smooth_actual E w a i
  smoothRead := smooth_actual_read E w a i
  gradient := native_source_gradient E a i
  covariance := native_source_covariance E a i
  cross := native_cross_density E a i w
  bracket := native_product_bracket E w a i
  floor := native_floor_stieltjes E w a i
  coverage := input_window_coverage E a
  traces := GivenHistoryDynamics.trace_convolution E

end
end MindFormal.A630MenuSearch
