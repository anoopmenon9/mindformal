import MindFormal.Run.A630MenuSearch.ProductIto
import MindFormal.Tools.A630MenuSearch.SourceContraction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A) (i : Fin (M a))
variable [DecidableEq (AugCoord (M a) (n a) (V a) (Λ a))]

def augmentedRead (d : MindDriftData (Fin (M a)) (n a) (V a) (Λ a)) (q : ℝ)
    (s : AugCoord (M a) (n a) (V a) (Λ a) → ℝ) : ℝ :=
  smoothInput d q i s+d.residue (fun l ↦ s (some (.inr (.inr (.inr (i,l))))))

def smoothState (R : ℝ≥0) := stateLocalization (augmentedState E w a i) R
def smoothRow
    (hc : ∀ ω, Continuous (fun t ↦ windowInput E w a i t ω))
    (R : ℝ≥0) (c : AugCoord (M a) (n a) (V a) (Λ a)) :=
  stateLocalizedRow H (augmentedState E w a i)
    (augmentedState_adapted_regular E w a i hc) (augmentedState_continuous E w a i)
    R (augmentedRows E w a c)

/-- Local Itô on the actual stopped native state and finite-variation
world. The residue is its actual increment, so it needs no C² extension. -/
def NativeSmoothLaw
    (hc : ∀ ω, Continuous (fun t ↦ windowInput E w a i t ω))
    {q : ℝ} (hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift q))
    (R : ℝ≥0) : Prop :=
  ∃ C : ℝ, ∃ hC : ∀ c t ω, |stateFirst (smoothInput (E.observed.member a).drift q i)
      (smoothState E w a i R t ω) c| ≤ C,
    ∀ᵐ ω ∂μ,
      augmentedRead a i (E.observed.member a).drift q (smoothState E w a i R H ω)-
        augmentedRead a i (E.observed.member a).drift q (smoothState E w a i R 0 ω) =
      ((E.observed.member a).drift.residue
          (fun l ↦ smoothState E w a i R H ω (some (.inr (.inr (.inr (i,l))))))-
        (E.observed.member a).drift.residue
          (fun l ↦ smoothState E w a i R 0 ω (some (.inr (.inr (.inr (i,l)))))))+
      finiteStieltjes (smoothInput (E.observed.member a).drift q i)
        (fun t ↦ smoothState E w a i R t ω)
        (fun t c ↦ localizedFiniteVariation (augmentedState E w a i) R
          (augmentedFV E w a i) c t ω) H+
      finiteStochasticTerm hB H (smoothInput_smooth hD i)
        (stateLocalization_predictable (augmentedState_adapted_regular E w a i hc)
          (augmentedState_continuous E w a i) R) hC (smoothRow E w a i hc R) ω+
      (1/2:ℝ)*finiteCovarianceTerm (smoothInput (E.observed.member a).drift q i) H
        (smoothRow E w a i hc R) (smoothState E w a i R) ω

theorem native_smooth_ito
    (hc : ∀ ω, Continuous (fun t ↦ windowInput E w a i t ω))
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ windowInput E w a i t ω) (Icc 0 H))
    {q : ℝ} (hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift q))
    (R : ℝ≥0) : NativeSmoothLaw E w a i hc hD R := by
  obtain ⟨C,hC,he⟩ := native_localized_ito hB (smoothInput_smooth hD i) H
    (augmentedRows E w a) (augmentedStart E w a i) (augmentedFV E w a i)
    (augmentedState E w a i) (augmentedState_adapted_regular E w a i hc)
    (augmentedState_continuous E w a i) (augmented_decomposition E w a i)
    (augmentedStart_measurable_regular E w a i hc)
    (augmentedFV_continuous E w a i)
    (augmentedFV_variation E w a i (.of_forall hc) hv) R
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with ω hω
  dsimp only [augmentedRead]
  convert congrArg (fun z : ℝ ↦
    (E.observed.member a).drift.residue
      (fun l ↦ smoothState E w a i R H ω (some (.inr (.inr (.inr (i,l))))))-
    (E.observed.member a).drift.residue
      (fun l ↦ smoothState E w a i R 0 ω (some (.inr (.inr (.inr (i,l))))))+z) hω using 1
  all_goals
    dsimp only [smoothState]
    try unfold MindFormal.A630MenuSearch.smoothRow
    ring

end
end MindFormal.A630MenuSearch
