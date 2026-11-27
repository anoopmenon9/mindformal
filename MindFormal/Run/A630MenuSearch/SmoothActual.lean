import MindFormal.Run.A630MenuSearch.NativeCoefficients
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A) (i : Fin (M a))

/-- The actual raw input, after every artificial state exit is removed
on its finite native prefix. The continuous FV world is retained in the
Stieltjes term; the residue is its actual increment. -/
def NativeSmoothActualLaw
    (hc : ∀ ω, Continuous (fun t ↦ windowInput E w a i t ω))
    {q : ℝ} (hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift q)) : Prop :=
  ∃ C : ℕ → ℝ, ∃ hC : ∀ (R : ℕ) c t ω,
      |stateFirst (smoothInput (E.observed.member a).drift q i)
        (smoothState E w a i R t ω) c| ≤ C R,
    ∀ᵐ ω ∂μ, ∀ᶠ R : ℕ in atTop,
      windowRaw E w a i H ω-windowRaw E w a i 0 ω =
      (windowResidue E w a i H ω-windowResidue E w a i 0 ω)+
      finiteStieltjes (smoothInput (E.observed.member a).drift q i)
        (fun t ↦ smoothState E w a i R t ω)
        (fun t c ↦ localizedFiniteVariation (augmentedState E w a i) R
          (augmentedFV E w a i) c t ω) H+
      finiteStochasticTerm hB H (smoothInput_smooth hD i)
        (stateLocalization_predictable (augmentedState_adapted_regular E w a i hc)
          (augmentedState_continuous E w a i) R) (hC R) (smoothRow E w a i hc R) ω+
      (1/2:ℝ)*finiteCovarianceTerm (smoothInput (E.observed.member a).drift q i) H
        (smoothRow E w a i hc R) (smoothState E w a i R) ω

theorem native_smooth_actual
    (hc : ∀ ω, Continuous (fun t ↦ windowInput E w a i t ω))
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ windowInput E w a i t ω) (Icc 0 H))
    {q : ℝ} (hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift q))
    (hq : ∀ᵐ ω ∂μ, ∀ t,
      E.observed.rawMode (min (min t H) (w.time ω)) ω a i = q) :
    NativeSmoothActualLaw E w a i hc hD := by
  choose C hC hE using fun R : ℕ ↦ native_smooth_ito E w a i hc hv hD R
  refine ⟨C,hC,?_⟩
  filter_upwards [ae_all_iff.mpr hE,smooth_actual_read E w a i (.of_forall hc) hq]
    with ω hω hr
  filter_upwards [eventually_stateLocalization_eq
    (augmentedState_continuous E w a i ω) H] with R hR
  have hh := hω R
  have hH := hR H le_rfl
  have h0 := hR 0 bot_le
  change smoothState E w a i R H ω = _ at hH
  change smoothState E w a i R 0 ω = _ at h0
  rw [hH,h0,hr H,hr 0] at hh
  exact hh

end
end MindFormal.A630MenuSearch
