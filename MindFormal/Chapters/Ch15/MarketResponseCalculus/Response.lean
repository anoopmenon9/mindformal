import MindFormal.Tools.MarketResponseCalculus.Accepted
import MindFormal.Tools.MarketResponseCalculus.Noise
import MindFormal.Chapters.Ch15.DistributionRead
set_option linter.style.header false

/-! Complete finite response statements, before any stationary-existence inference. -/
namespace MindFormal.MarketResponseCalculus
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal
open MindFormal.MarketComparisonMath

variable {K : Type*} [Fintype K]

def FixedSupport (F : ℝ → K → ℝ) (x : ℝ) : Prop :=
  ∀ i, F x i = 0 → ∀ᶠ y in 𝓝 x, F y i = 0

omit [Fintype K] in
theorem fixed_zero_derivative (F : ℝ → K → ℝ) (dot : K → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun y ↦ F y i) (dot i) x) (hf : FixedSupport F x) :
    ∀ i, F x i = 0 → dot i = 0 := by
  intro i hi
  have hz : HasDerivAt (fun y ↦ F y i) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hf i hi)
  exact (hd i).unique hz

structure AcceptedResponse (F : ℝ → K → ℝ) (dot price : K → ℝ) (x : ℝ) : Prop where
  normalized : ∑ i, acceptedProbability (F x) i = 1
  nonnegative : ∀ i, 0 ≤ acceptedProbability (F x) i
  unlogged : ∀ i, HasDerivAt (fun y ↦ acceptedProbability (F y) i)
    ((dot i - acceptedProbability (F x) i * ∑ j, dot j) / ∑ j, F x j) x
  zero_mass : ∀ i, F x i = 0 → HasDerivAt (fun y ↦ acceptedProbability (F y) i)
    (dot i / ∑ j, F x j) x
  mean_unlogged : HasDerivAt (fun y ↦ priceMean (acceptedProbability (F y)) price)
    (∑ i, ((dot i - acceptedProbability (F x) i * ∑ j, dot j) / ∑ j, F x j) * price i) x
  fixed_support : FixedSupport F x →
    (∀ i, HasDerivAt (fun y ↦ acceptedProbability (F y) i)
      (acceptedProbability (F x) i * (elasticity F dot x i -
        priceMean (acceptedProbability (F x)) (elasticity F dot x))) x) ∧
    HasDerivAt (fun y ↦ priceMean (acceptedProbability (F y)) price)
      (covariance (acceptedProbability (F x)) price (elasticity F dot x)) x ∧
    covariance (acceptedProbability (F x)) price (elasticity F dot x) = (1 / 2 : ℝ) *
      ∑ i, ∑ j, acceptedProbability (F x) i * acceptedProbability (F x) j *
        (price i - price j) * (elasticity F dot x i - elasticity F dot x j) ∧
    (SupportOrdered (acceptedProbability (F x)) price (elasticity F dot x) →
      0 ≤ covariance (acceptedProbability (F x)) price (elasticity F dot x) ∧
      ∀ i j, 0 < F x i → 0 < F x j → price i < price j →
        elasticity F dot x i < elasticity F dot x j →
        0 < covariance (acceptedProbability (F x)) price (elasticity F dot x))

theorem accepted_response (F : ℝ → K → ℝ) (dot price : K → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun y ↦ F y i) (dot i) x)
    (hn : ∀ i, 0 ≤ F x i) (ha : 0 < ∑ i, F x i) : AcceptedResponse F dot price x := by
  have hP := accepted_normalization (F x) ha
  have hPn : ∀ i, 0 ≤ acceptedProbability (F x) i := fun i ↦ div_nonneg (hn i) ha.le
  refine ⟨hP, hPn, accepted_derivative F dot x hd ha, ?_, ?_, ?_⟩
  · intro i hi
    simpa [acceptedProbability, hi] using accepted_derivative F dot x hd ha i
  · exact HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (accepted_derivative F dot x hd ha i).mul_const (price i)
  · intro hf
    have hz := fixed_zero_derivative F dot x hd hf
    refine ⟨accepted_elasticity_derivative F dot x hd ha hz,
      mean_covariance_derivative F dot price x hd ha hz,
      covariance_pair _ _ _ hP, ?_⟩
    intro hs
    refine ⟨covariance_nonnegative _ price _ _ hP hPn (fun _ _ _ _ h ↦ h) hs, ?_⟩
    intro i j hi hj hp he
    exact covariance_positive _ _ _ hP hPn hs (div_pos hi ha) (div_pos hj ha) hp he

structure FiniteOrder (a b price : K → ℝ) : Prop where
  normalized : (∑ i, acceptedProbability a i) = 1 ∧ (∑ i, acceptedProbability b i) = 1
  nonnegative : (∀ i, 0 ≤ acceptedProbability a i) ∧ (∀ i, 0 ≤ acceptedProbability b i)
  cross_order : (∀ i j, price i ≤ price j → b i * a j ≤ b j * a i) →
    ∀ f, CoOrdered price f →
      priceMean (acceptedProbability a) f ≤ priceMean (acceptedProbability b) f
  support_ratio_order : (∀ i, a i = 0 → b i = 0) →
    (∀ i j, 0 < a i → 0 < a j → price i ≤ price j → b i / a i ≤ b j / a j) →
    ∀ f, CoOrdered price f →
      priceMean (acceptedProbability a) f ≤ priceMean (acceptedProbability b) f
  upper_tails : (∀ i j, price i ≤ price j → b i * a j ≤ b j * a i) →
    ∀ cutoff, (∑ i, acceptedProbability a i * (if cutoff ≤ price i then 1 else 0)) ≤
      ∑ i, acceptedProbability b i * (if cutoff ≤ price i then 1 else 0)

theorem finite_order (a b price : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i) : FiniteOrder a b price := by
  refine ⟨⟨accepted_normalization a hA, accepted_normalization b hB⟩,
    ⟨fun i ↦ div_nonneg (ha i) hA.le, fun i ↦ div_nonneg (hb i) hB.le⟩,
    accepted_stochastic_order a b price hA hB, ?_, ?_⟩
  · intro hz hr
    exact accepted_stochastic_order a b price hA hB (support_ratio_cross a b price ha hz hr)
  · intro hr cutoff
    apply accepted_stochastic_order a b price hA hB hr
    intro i j hij
    by_cases hi : cutoff ≤ price i
    · simp [hi, hi.trans hij]
    · simp only [hi, ↓reduceIte]
      split_ifs <;> norm_num

structure NoiseControls (low high : ℝ) : Prop where
  normalized : ∀ h, (∑ i, twoMass h i) = 1
  nonnegative : ∀ h ∈ Icc (0 : ℝ) 1, ∀ i, 0 ≤ twoMass h i
  probability : ∀ h, acceptedProbability (twoMass h) = twoMass h
  variance : ∀ h, priceVariance (acceptedProbability (twoMass h)) (twoPrice low high) =
    (high - low) ^ 2 * h * (1 - h)
  derivative : ∀ h, HasDerivAt
    (fun y ↦ priceVariance (acceptedProbability (twoMass y)) (twoPrice low high))
    ((high - low) ^ 2 * (1 - 2 * h)) h
  below : ∀ h, h < 1 / 2 → 0 < (high - low) ^ 2 * (1 - 2 * h)
  above : ∀ h, 1 / 2 < h → (high - low) ^ 2 * (1 - 2 * h) < 0
  midpoint : (high - low) ^ 2 * (1 - 2 * (1 / 2 : ℝ)) = 0
  endpoints : priceVariance (acceptedProbability (twoMass 0)) (twoPrice low high) = 0 ∧
    priceVariance (acceptedProbability (twoMass 1)) (twoPrice low high) = 0
  gaussian_derivative : ∀ b p s, 0 < s → HasDerivAt (fun y ↦ cutoffAcceptance b p y)
    (-(b - p) * gaussianPDFReal 0 1 ((b - p) / s) / s ^ 2) s
  gaussian_signs : ∀ b p s, 0 < s →
    let d := -(b - p) * gaussianPDFReal 0 1 ((b - p) / s) / s ^ 2
    (d < 0 ↔ p < b) ∧ (d = 0 ↔ p = b) ∧ (0 < d ↔ b < p)
  gaussian_instrument : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (b p s : ℝ), 0 < s → HasLaw X (gaussianReal (b - p) ⟨s ^ 2, sq_nonneg s⟩) μ →
    μ.real {ω | 0 < X ω} = cutoffAcceptance b p s

omit [Fintype K] in
theorem noise_controls (low high : ℝ) (hp : low < high) : NoiseControls low high := by
  have hs : 0 < (high - low) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hp))
  refine ⟨two_mass_total, fun h hh ↦ two_mass_nonnegative hh, two_mass_probability,
    two_price_variance low high, two_price_variance_derivative low high,
    ?_, ?_, ?_, ?_, cutoff_derivative, cutoff_signs, ?_⟩
  · intro h hh
    exact mul_pos hs (by linarith)
  · intro h hh
    exact mul_neg_of_pos_of_neg hs (by linarith)
  · ring
  · constructor <;> rw [two_price_variance] <;> ring
  · intro Ω _ μ X b p s hscale hX
    have hv : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) ≠ 0 := by
      intro hz
      have hz' := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hz
      exact (sq_pos_of_pos hscale).ne' hz'
    have h := Transactions.gaussian_positive_chance hX hv
    change μ.real {ω | 0 < X ω} = Transactions.normalCDF ((b - p) / Real.sqrt (s ^ 2)) at h
    simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hscale, Transactions.normalCDF,
      cutoffAcceptance, standardCDF] using h

end
end MindFormal.MarketResponseCalculus
