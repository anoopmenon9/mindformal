import MindFormal.Tools.StateNoise
import MindFormal.Tools.ItoPartsStopped
set_option linter.style.header false

/-!
Integration by parts on the constructed state's own innovation. The reflection can be any
declared product of floors and caps: no finite-variation assertion about its regulator is
needed for an identity on the innovation. The integrand is the coefficient evaluated at the
constructed state, not an externally supplied solution or loading.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace ItoFiltration.StateNoise

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype I] [Fintype J] (S : StateNoise μ ℱ I J)

/-- The pathwise integration-by-parts expression for one row of the actual innovation.
For `w(s)=exp(νs)`, multiplication by `exp(-νt)` is the activity's noise convolution. -/
def driverParts (i : I) (w v : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  w t ω * S.driverPath t ω i -
    ∫ x in (0 : ℝ)..(t : ℝ), S.driverPath x.toNNReal ω i * v x ω

/-- Evaluating the amplitude at the actual state is predictable on the original filtration. -/
theorem native_amp_predictable (i : I) (j : J) :
    StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ S.coeff.amp z (S.state z.1 z.2) i j) := by
  have := S.probability
  have hX := S.state_spec.1.2.1.isStronglyPredictable_of_leftContinuous
    (fun ω _ ↦ (S.state_spec.1.1 ω).continuousWithinAt)
  exact S.coeff.stronglyMeasurable_amp hX.measurable i j

/-- The native amplitude class really evaluates the coefficient at the constructed state,
almost everywhere in the common predictable time/sample space. -/
theorem coeFn_native_amp (i : I) (j : J) :
    haveI := S.probability
    S.coeff.ampLp S.stateLp i j =ᵐ[predMeasure ℱ μ S.horizon]
      fun z ↦ S.coeff.amp z (S.state z.1 z.2) i j := by
  have := S.probability
  filter_upwards [S.coeff.coeFn_ampLp S.stateLp i j, S.memLp_state.coeFn_toLp]
    with z h1 h2
  exact h1.trans (congrArg (fun x ↦ S.coeff.amp z x i j) h2)

/-- The native integrand identification on almost every path at almost every horizon time. -/
theorem native_amp_ae_time (i : I) (j : J) :
    haveI := S.probability
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T S.horizon,
      S.coeff.ampLp S.stateLp i j (s, ω) = S.coeff.amp (s, ω) (S.state s ω) i j := by
  have := S.probability
  exact ae_ae_of_ae_predMeasure
    ((Lp.stronglyMeasurable _).measurableSet_eq_fun
      (S.native_amp_predictable i j)) (S.coeFn_native_amp i j)

/-- The weighted integrand on the state's own row is the pointwise weighted native loading.
The factor is bounded only on the working horizon and may read all the ground's sources. -/
theorem coeFn_weighted_native_amp (i : I) (j : J) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 S.horizon, ∀ ω, |w t ω| ≤ C) :
    haveI := S.probability
    mulWeightOn S.horizon w hw hC (S.coeff.ampLp S.stateLp i j)
      =ᵐ[predMeasure ℱ μ S.horizon]
        fun z ↦ w z.1 z.2 * S.coeff.amp z (S.state z.1 z.2) i j := by
  have := S.probability
  filter_upwards [coeFn_mulWeightOn S.horizon w hw hC (S.coeff.ampLp S.stateLp i j),
    S.coeFn_native_amp i j] with z h1 h2
  rw [h1, h2]

/-- **02.20.6–8, 04.26.2–4, 10.11.3: native integration by parts.** On one event of
probability one, at every time up to the horizon, the actual driver's pathwise expression
is the common-filtration integral of the weighted amplitude at the constructed state.
The C¹ factor has a continuous derivative almost surely; its predictable value has a
deterministic bound on the horizon. No restriction on the state's reflection is added. -/
theorem driverParts_eq_ito (i : I) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 S.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (S.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ Icc 0 (S.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x) :
    haveI := S.probability
    ∀ᵐ ω ∂μ, ∀ t ≤ S.horizon, S.driverParts i w v t ω =
      itoVecCont S.sources S.horizon
        (fun j ↦ mulWeightOn S.horizon (fun t ↦ w t) hw hC
          (S.coeff.ampLp S.stateLp i j)) t ω := by
  have := S.probability
  filter_upwards [S.driverPath_ae, itoVecCont_mulWeightOn_parts_all S.brownian
    S.horizon w v hw hC hv hd (S.coeff.ampLp S.stateLp i)] with ω hpath hparts t ht
  rw [hparts t ht, driverParts]
  simp_rw [hpath]

/-- The native pathwise expression has zero mean at every deterministic time. Random adapted
factors are allowed; the result does not discard an expectation of their terminal product. -/
theorem integral_driverParts_zero (i : I) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 S.horizon, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (S.horizon : ℝ)))
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ Icc 0 (S.horizon : ℝ),
      HasDerivAt (fun t ↦ w t ω) (v x ω) x) (t : ℝ≥0) (ht : t ≤ S.horizon) :
    ∫ ω, S.driverParts i w v t ω ∂μ = 0 := by
  have := S.probability
  let f := fun j ↦ mulWeightOn S.horizon (fun t ↦ w t) hw hC
    (S.coeff.ampLp S.stateLp i j)
  rw [integral_congr_ae ((S.driverParts_eq_ito i w v hw hC hv hd).mono fun ω h ↦ h t ht)]
  have h := (itoVecCont_martingale S.brownian S.horizon f).setIntegral_eq
    (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  rw [← h]
  simp only [(itoVecCont_spec S.brownian S.horizon f).2.1, integral_zero]

end ItoFiltration.StateNoise
end
end MindFormal
