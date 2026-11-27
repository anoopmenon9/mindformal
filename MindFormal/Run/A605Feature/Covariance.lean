import MindFormal.Run.A605Feature.Identity
import MindFormal.Tools.GroupsWorld.RowCrossMartingale
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-! Identification of the native difference bracket, including its cross
term, and its actual common-source martingale compensator. -/
namespace MindFormal.A605Feature
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype I]
  [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (a b : A) (left : I → Fin (N a)) (right : I → Fin (N b))

/-- The actual native activity loading, with every original source kept. -/
def nativeLoading (c : A) (i : Fin (N c)) (t : ℝ≥0) (ω : Ω) (j : J) : ℝ :=
  (E.observed.member c).amplitude
    (E.observed.path c t ω, E.observed.input t ω c, E.observed.rawMode t ω c)
    (.inr (.inl i)) j

/-- The covariance is subtracted twice; shared noise is never replaced
by independent marginal probes. This equality also covers zero or singular rows. -/
theorem nativeBracket_cross (H : ℝ≥0) (ω : Ω) :
    nativeBracket E a b left right H ω =
      ∑ i, ∫ s in Ioc 0 H,
        (∑ j, (nativeLoading E a (left i) s ω j)^2) +
        (∑ j, (nativeLoading E b (right i) s ω j)^2) -
        2*(∑ j, nativeLoading E a (left i) s ω j * nativeLoading E b (right i) s ω j)
          ∂timeMeasure := by
  unfold nativeBracket
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with s
  change (∑ j, (nativeLoading E a (left i) s ω j-nativeLoading E b (right i) s ω j)^2) = _
  calc
    _ = ∑ j, ((nativeLoading E a (left i) s ω j)^2 +
        (nativeLoading E b (right i) s ω j)^2 -
        2*(nativeLoading E a (left i) s ω j * nativeLoading E b (right i) s ω j)) :=
      Finset.sum_congr rfl (fun _ _ ↦ by ring)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- These are the original difference rows, stopped only by the actual
state exit and horizon. Their squared integral minus this bracket is a
true martingale; the native identification is `native_bracket`. -/
theorem difference_compensator (k : ℕ) {H : ℝ≥0} (hH : H ≤ k) (R : ℝ≥0) (i : I) :
    let X := horizonDifference E a b left right k H
    let f := stateLocalizedRow H X (horizonDifference_adapted E a b left right k H)
      (horizonDifference_continuous E a b left right k H) R
      (horizonRows E a b left right k hH i)
    Martingale (fun s ω ↦ rowCont hB H f s ω * rowCont hB H f s ω - rowCovPath f f s ω) ℱ μ :=
  rowCont_product_compensator hB H _ _

end
end MindFormal.A605Feature
