import MindFormal.Tools.A699Shared.ScalarRowIto
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The transformed source row retains every original driver and loading.
Only its scalar test derivative multiplies the original row. -/
def scalarItoRow (T : ℝ≥0) (r : OriginalRow ℱ μ T J)
    {X : ℝ≥0 → Ω → ℝ} (hp : IsStronglyPredictable ℱ X)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ s ω, |deriv f (X s ω)| ≤ C) : OriginalRow ℱ μ T J :=
  rowWeight T (fun s ω ↦ deriv f (X s ω))
    ((hf.continuous_deriv (by norm_num)).comp_stronglyMeasurable hp) hC r

omit [Countable J] [IsProbabilityMeasure μ] in
theorem scalarItoRow_coeff (T : ℝ≥0) (r : OriginalRow ℱ μ T J)
    {X : ℝ≥0 → Ω → ℝ} (hp : IsStronglyPredictable ℱ X)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ s ω, |deriv f (X s ω)| ≤ C) (j : J) :
    ∀ᵐ z ∂predMeasure ℱ μ T, scalarItoRow T r hp hf hC j z =
      deriv f (X z.1 z.2) * r j z :=
  coeFn_mulWeight T _ _ _ _

omit [Countable J] [IsProbabilityMeasure μ] in
theorem rowWeight_eq_of_eq (T : ℝ≥0) {w v : ℝ≥0 → Ω → ℝ}
    (hw : IsStronglyPredictable ℱ w) (hv : IsStronglyPredictable ℱ v)
    {C : ℝ} (hC : ∀ s ω, |w s ω| ≤ C) (hD : ∀ s ω, |v s ω| ≤ C)
    (r : OriginalRow ℱ μ T J) (he : w = v) :
    rowWeight T w hw hC r = rowWeight T v hv hD r := by
  subst v
  rfl

set_option maxHeartbeats 600000 in
-- The finite-row specialization elaborates dependent predictable-weight proofs.
/-- C2 scalar Itô with its actual original stochastic integral exposed.
Takes the physical decomposition and finite variation; provides the
identity with the constructed derivative-weighted original row. It neither
postulates a transformed noise nor merely substitutes a mean-zero variable.
Sol consumers evaluate the derivative and regulator on the stopped range. -/
theorem scalar_original_ito (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (r : OriginalRow ℱ μ T J) (c : Ω → ℝ) (A X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s, X s ω = c ω + A s ω + rowCont hB T r s ω)
    (hc : Measurable c) (hA : ∀ s, Measurable (A s))
    (hAc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hAv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T))
    (hp : IsStronglyPredictable ℱ X)
    (hXc : ∀ᵐ ω ∂μ, Continuous fun s ↦ X s ω)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hC : ∀ s ω, |deriv f (X s ω)| ≤ C) :
    ∀ᵐ ω ∂μ, f (X T ω) - f (X 0 ω) =
      StieltjesParts.localIntegral T (fun s ↦ A s ω) (fun s ↦ deriv f (X s ω)) +
        rowCont hB T (scalarItoRow T r hp hf hC) T ω +
          (1 / 2 : ℝ) * ∫ s in Ioc 0 T,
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
  have hi := finiteRowIto_boundedGradient hB hF T (fun _ : Unit ↦ r)
    (fun ω _ ↦ c ω) (fun _ ↦ A) Y
    (hX.mono fun ω hω s _ ↦ hω s) (measurable_pi_iff.mpr fun _ ↦ hc)
    (fun _ ↦ hA) (fun _ ↦ hAc) (fun _ ↦ hAv) hYp hYc hgrad
  have hew : stateGradientProcess (scalarTest f) Y () =
      fun s ω ↦ deriv f (X s ω) := by
    funext s ω
    exact scalarTest_first (hf.differentiable (by norm_num)) (Y s ω)
  have her : rowWeight T (stateGradientProcess (scalarTest f) Y ())
      (stateGradient_predictable hF hYp ()) (hgrad ()) r =
        scalarItoRow T r hp hf hC :=
    rowWeight_eq_of_eq T _ _ _ _ r hew
  have heM (ω : Ω) : finiteStochasticTerm hB T hF hYp hgrad (fun _ : Unit ↦ r) ω =
      rowCont hB T (scalarItoRow T r hp hf hC) T ω := by
    simp only [finiteStochasticTerm, Fintype.sum_unique, her]
  filter_upwards [hi] with ω hiω
  rw [heM] at hiω
  simpa only [finiteStieltjes, Fintype.sum_unique,
    scalarTest_first (hf.differentiable (by norm_num)), finiteCovarianceTerm,
    scalarTest_second hf, rowCovDensity_self, scalarTest, Y] using hiω

end
end MindFormal.A699Shared
