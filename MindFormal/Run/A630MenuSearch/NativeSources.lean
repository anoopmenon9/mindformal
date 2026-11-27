import MindFormal.Run.A630MenuSearch.ChainRate
import MindFormal.Run.A630MenuSearch.ActualInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  (a : A) (i : Fin (M a))

def nativeAugState (t : ℝ≥0) (ω : Ω) : AugCoord (M a) (n a) (V a) (Λ a) → ℝ :=
  liftState (E.observed.input t ω a i) (E.observed.path a t ω)
def nativeSource (t : ℝ≥0) (ω : Ω) (j : J) : AugCoord (M a) (n a) (V a) (Λ a) → ℝ :=
  liftState 0 ((E.observed.member a).amplitude
    (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a) · j)

omit [Fintype J] in
/-- The actual original martingale loading contains every value
component, W dx and x dW. The finite-variation world has zero loading. -/
theorem native_source_gradient (t : ℝ≥0) (ω : Ω)
    (hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift
      (E.observed.rawMode t ω a i))) (j : J) :
    fderiv ℝ (smoothInput (E.observed.member a).drift
      (E.observed.rawMode t ω a i) i) (nativeAugState E a i t ω) (nativeSource E a t ω j) =
      (∑ b, ∑ τ, stateFirst (driveBranch (E.observed.member a).drift
          (E.observed.rawMode t ω a i)) (driveProjection i (nativeAugState E a i t ω))
          (some (b,τ))*nativeSource E a t ω j (some (.inr (.inr (.inl (i,b,τ))))))+
      ∑ d, (mindRelation (E.observed.path a t ω) i d*
        nativeSource E a t ω j (activityCoord d)+
        mindActivity (E.observed.path a t ω) d*nativeSource E a t ω j (relationCoord i d)) :=
  smoothInput_martingale hD i _ _ rfl

/-- The full matrix over all kinds and horizons remains in D_vv. The
relation/activity covariance uses the same original source index. -/
theorem native_source_covariance (t : ℝ≥0) (ω : Ω)
    (hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift
      (E.observed.rawMode t ω a i))) :
    (1/2:ℝ)*(∑ c, ∑ c', stateSecond (smoothInput (E.observed.member a).drift
      (E.observed.rawMode t ω a i) i) (nativeAugState E a i t ω) c c'*
        (∑ j, nativeSource E a t ω j c*nativeSource E a t ω j c')) =
      (1/2:ℝ)*(∑ j, ∑ b, ∑ τ, ∑ b', ∑ τ',
        stateSecond (driveBranch (E.observed.member a).drift (E.observed.rawMode t ω a i))
          (driveProjection i (nativeAugState E a i t ω)) (some (b,τ)) (some (b',τ'))*
          nativeSource E a t ω j (some (.inr (.inr (.inl (i,b,τ)))))*
          nativeSource E a t ω j (some (.inr (.inr (.inl (i,b',τ'))))))+
      ∑ d, ∑ j, nativeSource E a t ω j (relationCoord i d)*
        nativeSource E a t ω j (activityCoord d) :=
  smoothInput_covariance hD i _ _ (fun _ ↦ rfl)

theorem native_cross_density {H : ℝ≥0} (w : E.observed.EquationWindow hB H)
    (d : Fin (M a)) : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
    t ≤ w.time ω → rowCovDensity (w.rows a (.inl (i,d))) (w.rows a (.inr (.inl d))) (t,ω) =
      ∑ j, nativeSource E a t ω j (relationCoord i d)*nativeSource E a t ω j (activityCoord d) := by
  filter_upwards [w.rows_native] with ω hn
  filter_upwards [hn] with t hn ht
  simp only [rowCovDensity, tsum_fintype, hn, ht, ite_true,
    nativeSource, liftState, relationCoord, activityCoord]

end
end MindFormal.A630MenuSearch
