import MindFormal.Tools.GroupsWorld.FiniteRowIto
import MindFormal.Tools.GroupsWorld.StochasticMean
import MindFormal.Tools.A605Feature.Stieltjes
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

def scalarTest (f : ℝ → ℝ) (z : Unit → ℝ) : ℝ := f (z ())

theorem scalarTest_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (scalarTest f) :=
  hf.comp (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).contDiff

theorem scalarTest_derivative {f : ℝ → ℝ} (hf : Differentiable ℝ f) (z : Unit → ℝ) :
    fderiv ℝ (scalarTest f) z = (deriv f (z ())) • ContinuousLinearMap.proj () := by
  have h := (hf (z ())).hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt
  exact h.fderiv

theorem scalarTest_first {f : ℝ → ℝ} (hf : Differentiable ℝ f) (z : Unit → ℝ) :
    stateFirst (scalarTest f) z () = deriv f (z ()) := by
  rw [stateFirst, scalarTest_derivative hf]
  simp [stateBasis]

theorem scalarTest_second {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : Unit → ℝ) :
    stateSecond (scalarTest f) z () () = deriv (deriv f) (z ()) := by
  have he : fderiv ℝ (scalarTest f) = fun y ↦
      (deriv f (y ())) • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ) :=
    funext (scalarTest_derivative (hf.differentiable (by norm_num)))
  have hd := (hf.differentiable_deriv_two (z ())).hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hd' : HasFDerivAt (fun y : Unit → ℝ ↦ deriv f (y ()))
      ((deriv (deriv f) (z ())) • ContinuousLinearMap.proj ()) z := hd
  rw [stateSecond, secondFDeriv, he, (hd'.smul_const
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)).fderiv]
  simp [stateBasis]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Scalar C2 Itô on an original source row, with an arbitrary continuous
finite-variation term. The finite-variation integral remains Stieltjes, so
singular reflection pushes are retained. Takes the actual decomposition,
measurability, variation and a bounded test derivative; constructs the
integrable zero-mean stochastic term and proves the identity. No generator
identity or martingale expectation is supplied. Sol consumers instantiate
the test and then evaluate the drift and regulator terms. -/
theorem scalar_row_ito (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (r : OriginalRow ℱ μ T J) (c : Ω → ℝ) (A X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s, X s ω = c ω + A s ω + rowCont hB T r s ω)
    (hc : Measurable c) (hA : ∀ s, Measurable (A s))
    (hAc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hAv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T))
    (hp : IsStronglyPredictable ℱ X)
    (hXc : ∀ᵐ ω ∂μ, Continuous fun s ↦ X s ω)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ s ω, |deriv f (X s ω)| ≤ C) :
    ∃ M : Ω → ℝ, Integrable M μ ∧ (∫ ω, M ω ∂μ) = 0 ∧
      ∀ᵐ ω ∂μ, f (X T ω) - f (X 0 ω) =
        StieltjesParts.localIntegral T (fun s ↦ A s ω) (fun s ↦ deriv f (X s ω)) +
          M ω + (1 / 2 : ℝ) * ∫ s in Ioc 0 T,
            deriv (deriv f) (X s ω) * rowEnergyDensity r (s, ω) ∂timeMeasure := by
  let Y : ℝ≥0 → Ω → Unit → ℝ := fun s ω _ ↦ X s ω
  have hYp : IsStronglyPredictable ℱ Y :=
    (show Continuous (fun x : ℝ ↦ fun _ : Unit ↦ x) from
      continuous_pi fun _ ↦ continuous_id).comp_stronglyMeasurable hp
  have hYc : ∀ᵐ ω ∂μ, Continuous fun s ↦ Y s ω :=
    hXc.mono fun ω hω ↦ continuous_pi fun _ ↦ hω
  have hF := scalarTest_smooth hf
  have hgrad : ∀ i s ω, |stateFirst (scalarTest f) (Y s ω) i| ≤ C := by
    intro i s ω
    cases i
    rw [scalarTest_first (hf.differentiable (by norm_num))]
    exact hC s ω
  let M := finiteStochasticTerm hB T hF hYp hgrad (fun _ : Unit ↦ r)
  refine ⟨M, ?_, ?_, ?_⟩
  · exact integrable_finsetSum Finset.univ fun i _ ↦
      (rowCont_memLp hB T T _).integrable one_le_two
  · exact finiteStochasticTerm_integral_zero hB T hF hYp hgrad _
  · have hi := finiteRowIto_boundedGradient hB hF T (fun _ : Unit ↦ r)
      (fun ω _ ↦ c ω) (fun _ ↦ A) Y
      (hX.mono fun ω hω s _ ↦ hω s) (measurable_pi_iff.mpr fun _ ↦ hc)
      (fun _ ↦ hA) (fun _ ↦ hAc) (fun _ ↦ hAv) hYp hYc hgrad
    filter_upwards [hi] with ω hiω
    simpa only [finiteStieltjes, Fintype.sum_unique, scalarTest_first
      (hf.differentiable (by norm_num)), finiteCovarianceTerm, scalarTest_second hf,
      rowCovDensity_self, scalarTest, Y] using hiω

end
end MindFormal.A699Shared
