import MindFormal.Tools.A617Market.FiniteLaw
import MindFormal.Tools.CompanionPrivatePrices.Information

set_option linter.style.header false

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open scoped BigOperators
open A617Market MarketComparisonMath

variable {Θ K : Type*} [Fintype Θ] [Fintype K]

/-- The declared squared-price-loss advantage over one rival. Positive is
better fit for the pooled benchmark. State and component weights are external
scoring conventions, not a pooling computation performed by a trader. -/
def fitGap (weight : Θ → ℝ) (law : Θ → K → ℝ) (price : K → ℝ)
    (pooled rival : Θ → ℝ) : ℝ :=
  ∑ θ, weight θ * ∑ k, law θ k *
    ((price k - rival θ) ^ 2 - (price k - pooled θ) ^ 2)

theorem fitGap_calibration (weight : Θ → ℝ) (law : Θ → K → ℝ) (price : K → ℝ)
    (pooled rival : Θ → ℝ) (total : ∀ θ, ∑ k, law θ k = 1) :
    fitGap weight law price pooled rival =
      2 * ∑ θ, weight θ * (pooled θ - rival θ) *
        (priceMean (law θ) price - (pooled θ + rival θ) / 2) := by
  unfold fitGap priceMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  have algebra (k : K) : law θ k *
      ((price k - rival θ)^2 - (price k - pooled θ)^2) =
      2 * (pooled θ - rival θ) * (law θ k * price k) +
        ((rival θ)^2 - (pooled θ)^2) * law θ k := by ring
  simp_rw [algebra]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, total θ]
  ring

/-- IM4.6 from the actual conditional mean bounds. No inference from an
unmeasured belief, no replacement of a ratio by its expected numerator. -/
theorem fitGap_margin (weight : Θ → ℝ) (P Q : Θ → K → ℝ) (price : K → ℝ)
    (pooled rival : Θ → ℝ) (totalP : ∀ θ, ∑ k, P θ k = 1)
    (totalQ : ∀ θ, ∑ k, Q θ k = 1) (hw : ∀ θ, 0 ≤ weight θ)
    (width error : Θ → ℝ)
    (meanBound : ∀ θ, |priceMean (P θ) price - priceMean (Q θ) price| ≤
      width θ * error θ) :
    |fitGap weight P price pooled rival - fitGap weight Q price pooled rival| ≤
      2 * ∑ θ, weight θ * |pooled θ - rival θ| * (width θ * error θ) := by
  rw [fitGap_calibration _ _ _ _ _ totalP, fitGap_calibration _ _ _ _ _ totalQ,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ θ, |weight θ * (pooled θ - rival θ) *
        (priceMean (P θ) price - (pooled θ + rival θ) / 2) -
        weight θ * (pooled θ - rival θ) *
        (priceMean (Q θ) price - (pooled θ + rival θ) / 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ θ, weight θ * |pooled θ - rival θ| *
        |priceMean (P θ) price - priceMean (Q θ) price| := by
      apply Finset.sum_congr rfl
      intro θ _
      rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_mul,
        abs_of_nonneg (hw θ)]
    _ ≤ _ := Finset.sum_le_sum fun θ _ ↦
      mul_le_mul_of_nonneg_left (meanBound θ) (mul_nonneg (hw θ) (abs_nonneg _))

theorem fitGap_tv_margin (weight : Θ → ℝ) (P Q : Θ → K → ℝ) (price : K → ℝ)
    (pooled rival : Θ → ℝ) (totalP : ∀ θ, ∑ k, P θ k = 1)
    (totalQ : ∀ θ, ∑ k, Q θ k = 1) (hw : ∀ θ, 0 ≤ weight θ)
    (lo hi : ℝ) (range : ∀ k, lo ≤ price k ∧ price k ≤ hi) :
    |fitGap weight P price pooled rival - fitGap weight Q price pooled rival| ≤
      2 * ∑ θ, weight θ * |pooled θ - rival θ| * ((hi - lo) * tv (P θ) (Q θ)) :=
  fitGap_margin weight P Q price pooled rival totalP totalQ hw
    (fun _ ↦ hi - lo) (fun θ ↦ tv (P θ) (Q θ))
    (fun θ ↦ expectation_range _ _ _ (totalP θ) (totalQ θ) lo hi range)

theorem fitGap_sign_transfer {native reference allowance : ℝ}
    (bound : |native - reference| ≤ allowance) :
    (allowance < reference → 0 < native) ∧
      (reference < -allowance → native < 0) := by
  constructor <;> intro h <;> linarith [(abs_le.mp bound).1, (abs_le.mp bound).2]

/-- A strict fit sign is guaranteed by a symmetric allowance exactly
when the signed reference gap exceeds it. A thin interval permits zero. -/
theorem robust_sign_iff (reference allowance : ℝ) (nonnegative : 0 ≤ allowance) :
    ((∀ native : ℝ, |native - reference| ≤ allowance → 0 < native) ↔
      allowance < reference) ∧
    ((∀ native : ℝ, |native - reference| ≤ allowance → native < 0) ↔
      reference < -allowance) := by
  constructor
  · constructor
    · intro all
      have := all (reference - allowance) (by simp [abs_of_nonneg nonnegative])
      linarith
    · intro strict native bound
      exact (fitGap_sign_transfer bound).1 strict
  · constructor
    · intro all
      have := all (reference + allowance) (by simp [abs_of_nonneg nonnegative])
      linarith
    · intro strict native bound
      exact (fitGap_sign_transfer bound).2 strict

/-- Separation survives the sum of both conditional allowances, rather
than a pointwise error for one unconditioned mean. -/
theorem finite_separation {P Q P' Q' : K → ℝ} {e e' : ℝ}
    (first : tv P Q ≤ e) (second : tv P' Q' ≤ e')
    (gap : e + e' < tv Q Q') : P ≠ P' := by
  intro equal
  subst P'
  have tri := tv_triangle Q P Q'
  rw [tv_symm Q P] at tri
  linarith

/-- A high-price frequency is an event of the normalized price law. -/
theorem coordinate_tv (P Q : K → ℝ) (totalP : ∑ k, P k = 1)
    (totalQ : ∑ k, Q k = 1) (high : K) : |P high - Q high| ≤ tv P Q := by
  classical
  have h := expectation_range P Q (fun k ↦ if k = high then 1 else 0)
    totalP totalQ 0 1 (fun k ↦ by split <;> norm_num)
  simpa using h

end
end MindFormal.CompanionPrivatePrices
