import MindFormal.Run.A605Feature.Covariance
import MindFormal.Tools.A605Feature.Drift
import MindTag
set_option linter.style.header false

/-! Exact BF1.3 on the actual moving native paths and their common
original noise. The behavioral clauses have no tags in this delivery. -/
namespace MindFormal.A605Feature
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype I]
  [DecidableEq I] [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 10.27.6, ORDER L606. P: any supplied complete native joint history,
its two actual feature projections, and a finite original Brownian source
basis on the declared joint filtration. H: their common activity rate and
ordinary minimal activity reflection at zero with no upper boundary. C:
BF1.3 integrated on every finite native horizon, with both original rows,
full moving I targets, true loading-difference bracket including covariance,
and twice the paired native normal Stieltjes term. Coverage and actual
state exits remove both localizations on the whole prefix, including the
finite-variation path. The normal term is nonpositive; the bracket is
nonnegative and has the original-row martingale compensator. No held bank,
noise independence, regulator density, filtration completeness, identity or
winner premise. W/v writers, gain, vector values, traces, focus, both clocks
and causal returns are the supplied native ones. Common-pattern,
dissipativity and loading bounds remain conditions of any subsequent
expectation estimate; no expectation bound is asserted without them.
No supplied proof step and no new constructed learning witness. -/
@[clause "10.27" 6]
theorem result_10_27_clause_6_L606
    (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
    (a b : A) (left : I → Fin (N a)) (right : I → Fin (N b))
    (hν : (E.observed.member a).activity.ν = (E.observed.member b).activity.ν)
    (hl : ∀ i, (E.normal.range a).lower (.inr (.inl (left i))) = some 0 ∧
      (E.normal.range a).upper (.inr (.inl (left i))) = none)
    (hr : ∀ i, (E.normal.range b).lower (.inr (.inl (right i))) = some 0 ∧
      (E.normal.range b).upper (.inr (.inl (right i))) = none) :
    (∀ H : ℝ≥0, ∀ᵐ ω ∂μ,
    ∃ k : ℕ, ∃ hH : H ≤ k, ∃ R : ℕ,
      H ≤ (E.equations.window k).time ω ∧
      ω ∈ stateInitialBall (horizonDifference E a b left right k H) R ∧
      (H : WithTop ℝ≥0) < exitTime (horizonDifference E a b left right k H) R ω ∧
      (∀ s ≤ H, stateLocalization (horizonDifference E a b left right k H) R s ω =
        difference E a b left right s ω) ∧
      (∀ i, EqOn (fun s ↦ localizedFiniteVariation
        (horizonDifference E a b left right k H) R
        (horizonVariation E a b left right k H) i s ω)
        (fun s ↦ nativeVariation E a b left right H i s ω) (Icc 0 H)) ∧
      energy (difference E a b left right H ω)-energy (difference E a b left right 0 ω) =
        nativeDriftTerm E a b left right H ω +
        localMartingale E a b left right k hH R ω + nativeBracket E a b left right H ω +
        nativeNormalTerm E a b left right H ω) ∧
    (∀ᵐ ω ∂μ, ∀ H, nativeNormalTerm E a b left right H ω ≤ 0) ∧
    (∀ H ω, 0 ≤ nativeBracket E a b left right H ω) ∧
    (∀ H ω, nativeDriftTerm E a b left right H ω =
      ∑ i, ∫ s in Ioc 0 H,
        2*(E.observed.member a).activity.ν * difference E a b left right s ω i *
          (target E.observed a s ω (left i)-target E.observed b s ω (right i)-
            difference E a b left right s ω i) ∂timeMeasure) ∧
    (∀ H ω, nativeBracket E a b left right H ω =
      ∑ i, ∫ s in Ioc 0 H,
        (∑ j, (nativeLoading E a (left i) s ω j)^2) +
        (∑ j, (nativeLoading E b (right i) s ω j)^2) -
        2*(∑ j, nativeLoading E a (left i) s ω j * nativeLoading E b (right i) s ω j)
          ∂timeMeasure) ∧
    (∀ (k : ℕ) (H : ℝ≥0) (hH : H ≤ k) R i,
      let X := horizonDifference E a b left right k H
      let f := stateLocalizedRow H X (horizonDifference_adapted E a b left right k H)
        (horizonDifference_continuous E a b left right k H) R
        (horizonRows E a b left right k hH i)
      Martingale (fun s ω ↦ rowCont hB H f s ω * rowCont hB H f s ω - rowCovPath f f s ω)
        ℱ μ) := by
  exact ⟨native_distance E a b left right,
    native_floor_nonpos E a b left right hl hr,
    nativeBracket_nonneg E a b left right,
    native_drift_targets E a b left right hν,
    nativeBracket_cross E a b left right,
    fun k _ hH R i ↦ difference_compensator E a b left right k hH R i⟩

end
end MindFormal.A605Feature
