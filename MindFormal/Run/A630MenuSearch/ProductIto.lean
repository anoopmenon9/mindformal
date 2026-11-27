import MindFormal.Run.A630MenuSearch.NativeWindow
import MindFormal.Run.A595Trade.Contracts
import MindFormal.Tools.A630MenuSearch.NativeIto
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration StochasticCalculus
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A) (i : Fin (M a))

abbrev predictionRead := coordinateProduct
  (fun j : Fin (M a) ↦ (.inl (i,j) : CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a)))
  (fun j ↦ .inr (.inl j))

abbrev predictionSmooth : ContDiff ℝ 2 (predictionRead (n := n) (V := V) (Λ := Λ) a i) :=
  coordinateProduct_smooth _ _

abbrev productState (R : ℝ≥0) := stateLocalization (A595Trade.windowState E w a) R
abbrev productRow (R : ℝ≥0) (c : CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a)) :=
  stateLocalizedRow H (A595Trade.windowState E w a) (A595Trade.windowState_adapted E w a)
    (A595Trade.windowState_continuous E w a) R (w.rows a c)
abbrev productFV (R : ℝ≥0) (c : CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a)) :=
  localizedFiniteVariation (A595Trade.windowState E w a) R (A595Trade.windowFV E w a) c

/-- This is the derived native product law, not a supplied covariance
identity. The FV terms retain the complete II/I drifts and the singular
activity-floor push; the original-row martingale and cross variation remain. -/
def NativeProductLaw (R : ℝ≥0) : Prop :=
  ∃ C : ℝ, ∃ hC : ∀ c t ω,
      |stateFirst (predictionRead (n := n) (V := V) (Λ := Λ) a i)
        (productState E w a R t ω) c| ≤ C,
    ∀ᵐ ω ∂μ,
      predictionRead (n := n) (V := V) (Λ := Λ) a i (productState E w a R H ω)-
        predictionRead (n := n) (V := V) (Λ := Λ) a i (productState E w a R 0 ω) =
      (∑ j, (StieltjesParts.localIntegral H
        (fun t ↦ productFV E w a R (.inr (.inl j)) t ω)
        (fun t ↦ mindRelation (productState E w a R t ω) i j)+
        StieltjesParts.localIntegral H
          (fun t ↦ productFV E w a R (.inl (i,j)) t ω)
          (fun t ↦ mindActivity (productState E w a R t ω) j)))+
      finiteStochasticTerm hB H (predictionSmooth (n := n) (V := V) (Λ := Λ) a i)
        (stateLocalization_predictable (A595Trade.windowState_adapted E w a)
          (A595Trade.windowState_continuous E w a) R) hC (productRow E w a R) ω+
      ∑ j, rowCovPath (productRow E w a R (.inl (i,j)))
        (productRow E w a R (.inr (.inl j))) H ω

theorem native_product_ito (R : ℝ≥0) :
    NativeProductLaw E w a i R := by
  classical
  obtain ⟨C,hC,he⟩ := if hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S then
    A595Trade.CompleteReadLaw_proved E w hnull a
      (predictionSmooth (n := n) (V := V) (Λ := Λ) a i) R
    else native_localized_ito hB
    (predictionSmooth (n := n) (V := V) (Λ := Λ) a i) H (w.rows a)
    (E.observed.path a 0) (A595Trade.windowFV E w a) (A595Trade.windowState E w a)
    (A595Trade.windowState_adapted E w a) (A595Trade.windowState_continuous E w a)
    (A595Trade.window_decomposition E w a)
    (((E.observed.adapted a 0).mono (ℱ.le 0)).measurable)
    (A595Trade.windowFV_continuous E w a) (A595Trade.windowFV_variation E w a) R
  refine ⟨C, hC, ?_⟩
  have hv c : ∀ᵐ ω ∂μ,
      BoundedVariationOn (fun t ↦ productFV E w a R c t ω) (Icc 0 H) :=
    (A595Trade.windowFV_variation E w a c).mono fun ω hω ↦
      localizedFiniteVariation_bv (A595Trade.windowFV E w a) H R c ω hω
  filter_upwards [he, ae_all_iff.mpr hv] with ω hω hvω
  have hcont := stateLocalization_continuous (A595Trade.windowState_continuous E w a) R ω
  have hAc c : ContinuousOn (fun t ↦ productFV E w a R c t ω) (Icc 0 H) :=
    (localizedFiniteVariation_continuous (X := A595Trade.windowState E w a)
      (A595Trade.windowFV E w a) (A595Trade.windowFV_continuous E w a) R c ω).continuousOn
  rw [product_stieltjes _ _ H _ _ hcont.continuousOn hAc hvω,
    product_covariance] at hω
  change _ = _ at hω
  dsimp only [mindRelation, mindActivity]
  linarith only [hω]

/-- The original-row covariance in the product law is the actual
quadratic-covariation limit, including common sources. -/
theorem native_product_bracket (R : ℝ≥0) (j : Fin (M a)) (t : ℝ≥0) :
    TendstoInMeasure μ
      (fun k ↦ quadraticCovariationApprox
        (rowCont hB H (productRow E w a R (.inl (i,j))))
        (rowCont hB H (productRow E w a R (.inr (.inl j)))) t (k+1))
      Filter.atTop (rowCovPath (productRow E w a R (.inl (i,j)))
        (productRow E w a R (.inr (.inl j))) t) :=
  rowCont_crossVariation hB H _ _ t

end
end MindFormal.A630MenuSearch
