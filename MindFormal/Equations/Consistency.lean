import MindFormal.Equations.ReportIllustrations
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory

/-- 05.23 (23.4): the clipped affine cumulative distribution used by the
uniform replacement-support reference. Its interpretation as a distribution
requires ordered support endpoints and the supplied preparation measure. -/
def detailCDF (low high u : ℝ) : ℝ := min 1 (max 0 ((u - low) / (high - low)))

/-- 05.23 (23.4): if each original-detail event has the declared marginal
replacement probability, its finite indicator count has expectation N times
that cumulative distribution. This proves the expectation calculation without
independence across details; native open reporting must identify the events. -/
theorem expected_consistency {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (details : Finset I)
    (original : I → Set Ω) (low high advantage : ℝ)
    (hm : ∀ i ∈ details, MeasurableSet (original i))
    (hd : ∀ i ∈ details, μ.real (original i) = detailCDF low high advantage) :
    (∫ z, ∑ i ∈ details, (original i).indicator (fun _ ↦ (1 : ℝ)) z ∂μ) =
      (details.card : ℝ) * detailCDF low high advantage := by
  rw [integral_finsetSum details (fun i hi ↦ (integrable_const _).indicator (hm i hi))]
  calc
    ∑ i ∈ details, ∫ z, (original i).indicator (fun _ ↦ (1 : ℝ)) z ∂μ =
        ∑ _i ∈ details, detailCDF low high advantage := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_indicator_const (1 : ℝ) (hm i hi)]
      simpa using hd i hi
    _ = _ := by simp

/-- 05.23: the clipped reference consistency curve cannot increase with
assigned delay when the detail advantage has a nonnegative exponential decay
rate. Strict loss additionally requires crossing support mass with an error
margin; the weak order remains valid on either clipping plateau. -/
theorem consistency_curve_antitone {low high initial rate N early late : ℝ}
    (hends : low < high) (hi : 0 ≤ initial) (hr : 0 ≤ rate)
    (hN : 0 ≤ N) (ht : early ≤ late) :
    N * detailCDF low high (initial * Real.exp (-rate * late)) ≤
      N * detailCDF low high (initial * Real.exp (-rate * early)) := by
  apply mul_le_mul_of_nonneg_left _ hN
  apply min_le_min_left
  apply max_le_max_left
  apply (div_le_div_iff_of_pos_right (sub_pos.mpr hends)).mpr
  have he : Real.exp (-rate * late) ≤ Real.exp (-rate * early) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ht hr])
  nlinarith [mul_le_mul_of_nonneg_left he hi]

/-- 05.23 (23.5): two means within the same certified error of a common
reference count differ by at most twice that error. This is a bound on means,
not a per-participant claim and not an inference from nonsignificance. -/
theorem matched_consistency_error {first second reference error : ℝ}
    (hfirst : |first - reference| ≤ error) (hsecond : |second - reference| ≤ error) :
    |first - second| ≤ 2 * error := by
  have ht := abs_add_le (first - reference) (reference - second)
  rw [abs_sub_comm reference second] at ht
  have hid : first - reference + (reference - second) = first - second := by ring
  rw [hid] at ht
  linarith

/-- 05.23 (23.8): separated belief categories on the good event give the
stated expectation gap, charging the full six-point adverse difference on a
failure. The category and native motor-report certificates are explicit
premises; retained event activity alone does not certify a confidence margin. -/
theorem confidence_mean_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : Set Ω) (hm : MeasurableSet good)
    (ratingGap : Ω → ℝ) (hint : Integrable ratingGap μ) {high low ε : ℝ}
    (hgap : low ≤ high) (hfail : μ.real goodᶜ ≤ ε)
    (hon : ∀ z ∈ good, high - low ≤ ratingGap z)
    (hoff : ∀ z ∉ good, -(6 : ℝ) ≤ ratingGap z) :
    (high - low) * (1 - ε) - 6 * ε ≤ ∫ z, ratingGap z ∂μ := by
  exact bounded_read_gap μ good hm ratingGap hint (sub_nonneg.mpr hgap)
    (by norm_num) hfail hon hoff

end
end MindFormal
