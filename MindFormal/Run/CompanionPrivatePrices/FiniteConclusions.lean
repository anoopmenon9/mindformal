import MindFormal.Run.CompanionPrivatePrices.OriginalComparison
import MindFormal.Run.CompanionPrivatePrices.Pooling

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A617Market MarketComparisonMath
open scoped NNReal BigOperators

variable {Ω Θ J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

namespace NativeComparison
variable (D : NativeComparison (Θ := Θ) (K := K) (M := M) (n := n)
  (V := V) (Λ := Λ) (hB := hB))

omit [Countable J] in
theorem frequency_bound (θ : Θ) (high : Fin K) :
    |D.channel.law θ high - D.referenceLaw θ high| ≤ D.error θ :=
  (coordinate_tv _ _ (D.channel.probability θ).2
    (D.reference_probability θ).2 high).trans (D.tv_bound θ)

omit [Countable J] in
theorem frequency_order (θ θ' : Θ) (high : Fin K)
    (gap : D.error θ + D.error θ' < D.referenceLaw θ high - D.referenceLaw θ' high) :
    D.channel.law θ' high < D.channel.law θ high := by
  have first := abs_le.mp (D.frequency_bound θ high)
  have second := abs_le.mp (D.frequency_bound θ' high)
  linarith

variable [Fintype Θ]

def fitAllowance (weight pooled rival : Θ → ℝ) (lo hi : ℝ) : ℝ :=
  2 * ∑ θ, weight θ * |pooled θ - rival θ| * ((hi - lo) * D.error θ)

omit [Countable J] in
theorem fitAllowance_nonnegative (weight pooled rival : Θ → ℝ) (lo hi : ℝ)
    (nonnegative : ∀ θ, 0 ≤ weight θ) (ordered : lo ≤ hi) :
    0 ≤ D.fitAllowance weight pooled rival lo hi := by
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun θ _ ↦ mul_nonneg
    (mul_nonneg (nonnegative θ) (abs_nonneg _))
    (mul_nonneg (sub_nonneg.mpr ordered) ((tv_nonneg _ _).trans (D.tv_bound θ)))

/-- Full finite conclusions, with explicit denominators, joint probability,
separation, high-frequency, mean, variance and calibration allowances. This
does not assert a finite-sample decoder or a stationary occupation transfer. -/
structure FiniteConclusions (weight pooled rival : Θ → ℝ) (lo hi : ℝ) : Prop where
  accepted : ∀ θ, 0 < ∑ k, D.channel.mass θ k
  conditional : ∀ θ, tv (D.channel.law θ) (D.referenceLaw θ) ≤ D.error θ
  mean : ∀ θ, |priceMean (D.channel.law θ) D.price -
    priceMean (D.referenceLaw θ) D.price| ≤ (hi - lo) * D.error θ
  variance : ∀ θ, |priceVariance (D.channel.law θ) D.price -
    priceVariance (D.referenceLaw θ) D.price| ≤ (hi - lo)^2 * D.error θ
  separation : ∀ θ θ',
    D.error θ + D.error θ' < tv (D.referenceLaw θ) (D.referenceLaw θ') →
    D.channel.law θ ≠ D.channel.law θ'
  frequency : ∀ θ θ' high,
    D.error θ + D.error θ' < D.referenceLaw θ high - D.referenceLaw θ' high →
    D.channel.law θ' high < D.channel.law θ high
  pooling : ∀ {U : Type*} [Nonempty U] (target : Θ → U),
    (∀ θ θ', target θ ≠ target θ' →
      D.error θ + D.error θ' < tv (D.referenceLaw θ) (D.referenceLaw θ')) →
    Identifies D.channel.law target
  fit : |fitGap weight D.channel.law D.price pooled rival -
    fitGap weight D.referenceLaw D.price pooled rival| ≤ D.fitAllowance weight pooled rival lo hi
  success : D.fitAllowance weight pooled rival lo hi <
    fitGap weight D.referenceLaw D.price pooled rival →
    0 < fitGap weight D.channel.law D.price pooled rival
  failure : fitGap weight D.referenceLaw D.price pooled rival <
    -D.fitAllowance weight pooled rival lo hi →
    fitGap weight D.channel.law D.price pooled rival < 0
  thin :
    ((∀ native : ℝ, |native - fitGap weight D.referenceLaw D.price pooled rival| ≤
      D.fitAllowance weight pooled rival lo hi → 0 < native) ↔
        D.fitAllowance weight pooled rival lo hi <
          fitGap weight D.referenceLaw D.price pooled rival) ∧
    ((∀ native : ℝ, |native - fitGap weight D.referenceLaw D.price pooled rival| ≤
      D.fitAllowance weight pooled rival lo hi → native < 0) ↔
        fitGap weight D.referenceLaw D.price pooled rival <
          -D.fitAllowance weight pooled rival lo hi)

omit [Countable J] in
theorem finite_conclusions (weight pooled rival : Θ → ℝ)
    (nonnegative : ∀ θ, 0 ≤ weight θ) (lo hi : ℝ)
    (ordered : lo ≤ hi) (range : ∀ k, lo ≤ D.price k ∧ D.price k ≤ hi) :
    D.FiniteConclusions weight pooled rival lo hi := by
  have fit := D.fit_bound weight pooled rival nonnegative D.price lo hi ordered range
  exact {
    accepted := D.channel.positive
    conditional := D.tv_bound
    mean := fun θ ↦ D.mean_bound θ D.price lo hi ordered range
    variance := fun θ ↦ D.variance_bound θ D.price lo hi ordered range
    separation := D.separation
    frequency := D.frequency_order
    pooling := D.pooling
    fit := fit
    success := (fitGap_sign_transfer fit).1
    failure := (fitGap_sign_transfer fit).2
    thin := robust_sign_iff _ _ (D.fitAllowance_nonnegative weight pooled rival lo hi
      nonnegative ordered) }

end NativeComparison
end
end MindFormal.CompanionPrivatePrices
