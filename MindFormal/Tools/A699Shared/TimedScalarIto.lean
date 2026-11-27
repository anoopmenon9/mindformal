import MindFormal.Tools.A699Shared.ProductTest
import MindFormal.Tools.A699Shared.ScalarRowIto
import MindFormal.Tools.A617Transaction.TimedRead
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

omit [IsProbabilityMeasure μ] in
theorem rowCov_zero_left (T : ℝ≥0) (r : OriginalRow ℱ μ T J) :
    rowCovDensity (0 : OriginalRow ℱ μ T J) r =ᵐ[predMeasure ℱ μ T] 0 := by
  have hz : ∀ᵐ z ∂predMeasure ℱ μ T, ∀ j,
      (0 : OriginalRow ℱ μ T J) j z = 0 :=
    ae_all_iff.mpr fun _ ↦ Lp.coeFn_zero ℝ 2 _
  filter_upwards [hz] with z hz
  simp only [rowCovDensity, hz, zero_mul, tsum_zero, Pi.zero_apply]

omit [IsProbabilityMeasure μ] in
theorem rowCov_zero_right (T : ℝ≥0) (r : OriginalRow ℱ μ T J) :
    rowCovDensity r (0 : OriginalRow ℱ μ T J) =ᵐ[predMeasure ℱ μ T] 0 := by
  filter_upwards [rowCov_zero_left T r] with z hz
  simpa only [rowCovDensity, mul_comm] using hz

theorem rowCov_zero_left_sections (T : ℝ≥0) (r : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 T),
      rowCovDensity (0 : OriginalRow ℱ μ T J) r (s, ω) = 0 :=
  ae_ae_of_ae_predMeasure
    (measurableSet_eq_fun (rowCovDensity_measurable 0 r) measurable_const)
    (rowCov_zero_left T r)

theorem rowCov_zero_right_sections (T : ℝ≥0) (r : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 T),
      rowCovDensity r (0 : OriginalRow ℱ μ T J) (s, ω) = 0 :=
  ae_ae_of_ae_predMeasure
    (measurableSet_eq_fun (rowCovDensity_measurable r 0) measurable_const)
    (rowCov_zero_right T r)

/-- Time-dependent scalar Itô on the original source row. Takes the
actual continuous semimartingale decomposition, arbitrary continuous
finite variation, C2 clock and state tests, and their gradient bounds.
Provides both time and state derivatives and the quadratic correction,
with an integrable zero-mean stochastic term. Sol consumers use an
exponential clock and a Neumann eigenfunction to derive killed moments. -/
theorem timed_scalar_ito (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (r : OriginalRow ℱ μ T J) (c : Ω → ℝ) (A X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s, X s ω = c ω + A s ω + rowCont hB T r s ω)
    (hc : Measurable c) (hA : ∀ s, Measurable (A s))
    (hAc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hAv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T))
    (hp : IsStronglyPredictable ℱ X)
    (hXc : ∀ᵐ ω ∂μ, Continuous fun s ↦ X s ω)
    {g f : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f)
    {C : ℝ} (hCt : ∀ (s : ℝ≥0) ω, |deriv g (min s T : ℝ≥0) * f (X s ω)| ≤ C)
    (hCx : ∀ (s : ℝ≥0) ω, |g (min s T : ℝ≥0) * deriv f (X s ω)| ≤ C) :
    ∃ M : Ω → ℝ, Integrable M μ ∧ (∫ ω, M ω ∂μ) = 0 ∧
      ∀ᵐ ω ∂μ, g T * f (X T ω) - g 0 * f (X 0 ω) =
        (∫ s in Ioc 0 T, deriv g (min s T : ℝ≥0) * f (X s ω) ∂timeMeasure) +
        StieltjesParts.localIntegral T (fun s ↦ A s ω)
          (fun s ↦ g (min s T : ℝ≥0) * deriv f (X s ω)) + M ω +
        (1 / 2 : ℝ) * ∫ s in Ioc 0 T,
          g (min s T : ℝ≥0) * deriv (deriv f) (X s ω) * rowEnergyDensity r (s, ω)
            ∂timeMeasure := by
  let clock : ℝ≥0 → Ω → ℝ := fun s _ ↦ (min s T : ℝ≥0)
  let Y : ℝ≥0 → Ω → Bool → ℝ := fun s ω i ↦ if i then X s ω else clock s ω
  let V : Bool → ℝ≥0 → Ω → ℝ := fun i ↦ if i then A else clock
  let R : Bool → OriginalRow ℱ μ T J := fun i ↦ if i then r else 0
  have hclock : ∀ ω, Continuous fun s ↦ clock s ω := fun _ ↦
    NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  have hap : StronglyAdapted ℱ clock := fun _ ↦ stronglyMeasurable_const
  have hcp := hap.isStronglyPredictable_of_leftContinuous
    (fun ω _ ↦ (hclock ω).continuousWithinAt)
  have hYp : IsStronglyPredictable ℱ Y := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ fun i : Bool ↦ if i then p.2 else p.1) :=
      continuous_pi fun i ↦ by
        cases i
        · exact continuous_fst
        · exact continuous_snd
    exact hcont.comp_stronglyMeasurable (hcp.prodMk hp)
  have hYc : ∀ᵐ ω ∂μ, Continuous fun s ↦ Y s ω := by
    filter_upwards [hXc] with ω hω
    apply continuous_pi
    intro i
    cases i
    · exact hclock ω
    · exact hω
  have hF := productTest_smooth hg hf
  have hgrad : ∀ i s ω, |stateFirst (productTest g f) (Y s ω) i| ≤ C := by
    intro i s ω
    rw [productTest_first (hg.differentiable (by norm_num)) (hf.differentiable (by norm_num))]
    cases i
    · exact hCt s ω
    · exact hCx s ω
  have hVv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun s ↦ V i s ω) (Icc 0 T) := by
    intro i
    cases i
    · exact Eventually.of_forall fun _ ↦
        (show MonotoneOn (fun s : ℝ≥0 ↦ (min s T : ℝ≥0).toReal) (Icc 0 T) from
          fun _ _ _ _ h ↦ min_le_min_right T h).boundedVariationOn (C := (T : ℝ))
            (fun s _ ↦ by
              change |(min s T : ℝ≥0).toReal| ≤ (T : ℝ)
              rw [abs_of_nonneg (min s T).coe_nonneg]
              exact_mod_cast min_le_right s T)
    · exact hAv
  let M := finiteStochasticTerm hB T hF hYp hgrad R
  refine ⟨M, integrable_finsetSum Finset.univ (fun i _ ↦
    (rowCont_memLp hB T T _).integrable one_le_two),
    finiteStochasticTerm_integral_zero hB T hF hYp hgrad R, ?_⟩
  have hi := finiteRowIto_boundedGradient hB hF T R
    (fun ω i ↦ if i then c ω else 0) V Y
    (by
      filter_upwards [hX, rowCont_loading_zero hB T] with ω hx hz s i
      cases i
      · simp [Y, V, R, hz]
      · exact hx s)
    (by
      apply Measurable.of_eval
      intro i
      cases i
      · exact measurable_const
      · exact hc)
    (fun i s ↦ by
      cases i
      · exact measurable_const
      · exact hA s)
    (fun i ↦ by
      cases i
      · exact Eventually.of_forall fun ω ↦ (hclock ω).continuousOn
      · exact hAc)
    hVv hYp hYc hgrad
  filter_upwards [hi, hXc, rowCov_zero_left_sections T r,
    rowCov_zero_right_sections T r,
    rowCov_zero_left_sections T (0 : OriginalRow ℱ μ T J)]
    with ω hi hx h0r hr0 h00
  have htime : StieltjesParts.localIntegral T (fun s : ℝ≥0 ↦ (min s T : ℝ≥0).toReal)
      (fun s ↦ deriv g (min s T : ℝ≥0) * f (X s ω)) =
      ∫ s in Ioc 0 T, deriv g (min s T : ℝ≥0) * f (X s ω) ∂timeMeasure := by
    have hcont : ContinuousOn (fun s : ℝ≥0 ↦ deriv g (min s T : ℝ≥0) * f (X s ω))
        (Icc 0 T) := ((hg.differentiable_deriv_two.continuous.comp (hclock ω)).mul
          (hf.continuous.comp hx)).continuousOn
    rw [A617Transaction.clock_integral (H := T) (T := T) le_rfl _ hcont]
    simpa using (StieltjesParts.setIntegral_timeMeasure_eq_interval
      (fun x : ℝ ↦ deriv g (min x.toNNReal T : ℝ≥0) * f (X x.toNNReal ω))
      (show (0 : ℝ≥0) ≤ T from bot_le)).symm
  have hcov : finiteCovarianceTerm (productTest g f) T R Y ω =
      ∫ s in Ioc 0 T, g (min s T : ℝ≥0) * deriv (deriv f) (X s ω) * rowEnergyDensity r (s, ω)
        ∂timeMeasure := by
    simp only [finiteCovarianceTerm, Fintype.sum_bool, R, Bool.false_eq_true, ↓reduceIte]
    have hz (u : ℝ≥0 → ℝ) (v : ℝ≥0 → ℝ)
        (hv : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 T), v s = 0) :
        (∫ s in Ioc 0 T, u s * v s ∂timeMeasure) = 0 := by
      calc
        _ = ∫ _ in Ioc 0 T, (0 : ℝ) ∂timeMeasure :=
          integral_congr_ae (hv.mono fun s hs ↦ by rw [hs, mul_zero])
        _ = 0 := integral_zero _ _
    rw [hz _ _ h00, hz _ _ h0r, hz _ _ hr0]
    simp only [add_zero]
    apply integral_congr_ae
    filter_upwards with s
    rw [productTest_second_state hg hf, rowCovDensity_self]
    simp only [Y, Bool.false_eq_true, ↓reduceIte, clock]
  simp only [finiteStieltjes, Fintype.sum_bool,
    productTest_first (hg.differentiable (by norm_num)) (hf.differentiable (by norm_num)),
    Y, V, Bool.false_eq_true, ↓reduceIte, clock, productTest, min_self] at hi
  rw [htime, hcov] at hi
  norm_num only [min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le), NNReal.coe_zero] at hi
  linear_combination hi

end
end MindFormal.A699Shared
