import MindFormal.Example.CompanionExchange.Enclosure
import MindFormal.Example.ReceiptTiming.Numbers
import MindFormal.Tools.CompanionExchange.Comparison

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set ReceiptTiming A617Market.Prepared

theorem exponential_intervals :
    (2018/10000 : ℝ) < Real.exp (-8/5) ∧ Real.exp (-8/5) < 2020/10000 ∧
      (407/10000 : ℝ) < Real.exp (-16/5) ∧ Real.exp (-16/5) < 409/10000 := by
  let q := Real.exp (-4/5 : ℝ)
  have hq : (44932896/100000000 : ℝ) < q ∧ q < 44932897/100000000 :=
    exp_four_fifths_bounds
  have h2 : Real.exp (-8/5 : ℝ) = q^2 := by
    dsimp [q]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (-16/5 : ℝ) = q^4 := by
    rw [show (-16/5 : ℝ) = (-8/5) + (-8/5) by ring, Real.exp_add, h2]
    ring
  have hq2 : (44932896/100000000 : ℝ)^2 < q^2 ∧
      q^2 < (44932897/100000000 : ℝ)^2 := by
    constructor <;> nlinarith [sq_nonneg (q-44932896/100000000),
      sq_nonneg (q-44932897/100000000)]
  have hq4 : (44932896/100000000 : ℝ)^4 < q^4 ∧
      q^4 < (44932897/100000000 : ℝ)^4 := by
    constructor <;> nlinarith [sq_nonneg (q^2-(44932896/100000000 : ℝ)^2),
      sq_nonneg (q^2-(44932897/100000000 : ℝ)^2)]
  rw [h2, h4]
  constructor
  · nlinarith [hq2.1]
  constructor
  · nlinarith [hq2.2]
  constructor <;> nlinarith [hq4.1, hq4.2]

theorem reference_output (K t : ℝ) :
    output (reference K t) a = rewardValue K t - costValue t ∧
      output (reference K t) b = 1 := by
  norm_num [output, reference, ReceiptTiming.heldState, referenceState, mindValue,
    referenceValues, rewardValue, costValue, a, b]

theorem SharpTube.output_bound {ε K : ℝ} {R : ExchangePath ε K} (T : SharpTube R)
    {t : ℝ} (ht : t ∈ Icc 0 (10 : ℝ)) (i : Content) :
    |output (R.state t) i - output (reference K t) i| ≤ 2*valueRadius ε noiseRadius := by
  have hp := abs_le.mp (T.value t ht i 0)
  have hn := abs_le.mp (T.value t ht i 1)
  apply abs_le.mpr
  unfold output
  constructor <;> linarith

theorem SharpTube.approval_bound {ε K : ℝ} {R : ExchangePath ε K} (T : SharpTube R) :
    |(output (R.state 10) a - output (R.state 10) b) - referenceGap K| ≤
      4*valueRadius ε noiseRadius := by
  have ha := abs_le.mp (T.output_bound (t := 10) (by norm_num) a)
  have hb := abs_le.mp (T.output_bound (t := 10) (by norm_num) b)
  rw [(reference_output K 10).1] at ha
  rw [(reference_output K 10).2] at hb
  apply abs_le.mpr
  unfold referenceGap
  constructor <;> linarith

theorem printed_radii :
    presenceRadius epsilon noiseRadius = activityError ∧
      valueRadius epsilon noiseRadius = valueError := by
  norm_num [presenceRadius, valueRadius, activityError, valueError, epsilon,
    noiseRadius, noiseBudget]

theorem SharpTube.focus_margins {K : ℝ} {R : ExchangePath epsilon K} (T : SharpTube R)
    {t : ℝ} (ht : t ∈ Icc 0 (10 : ℝ)) :
    (39997/100000 : ℝ) < mindActivity (R.state t) a ∧
      ∀ i, i ≠ a → mindActivity (R.state t) i < 23/10^6 := by
  have he := error_numbers.1
  rw [← printed_radii.1] at he
  have ha := abs_le.mp (T.activity t ht a)
  simp only [referencePresence, ite_true] at ha
  refine ⟨by linarith, ?_⟩
  intro i hi
  have h := abs_le.mp (T.activity t ht i)
  simp only [referencePresence, hi, ite_false, sub_zero] at h
  linarith

theorem reference_low : rewardValue (1/25) 10 - costValue 10 < (460/1000 : ℝ) := by
  have h := exponential_intervals
  norm_num only [rewardValue, costValue]
  linarith [h.2.1, h.2.2.2]

theorem reference_high : (1975/1000 : ℝ) < rewardValue (4/5) 10 - costValue 10 := by
  have h := Real.exp_pos (-16/5 : ℝ)
  norm_num only [rewardValue, costValue]
  linarith

/-- W2.4 yields both complete low-delivery comparisons before any return. -/
theorem SharpTube.return_margins {R : ExchangePath epsilon (1 / 25)} (T : SharpTube R) :
    1/2 < output (R.state 10) b - output (R.state 10) a ∧
      (985/1000 : ℝ) < output (R.state 10) b ∧
      output (R.state 10) a < (475/1000 : ℝ) := by
  have ha := abs_le.mp (T.output_bound (t := 10) (by norm_num) a)
  have hb := abs_le.mp (T.output_bound (t := 10) (by norm_num) b)
  have hg := abs_le.mp T.approval_bound
  rw [(reference_output (1/25) 10).1, printed_radii.2] at ha
  rw [(reference_output (1/25) 10).2, printed_radii.2] at hb
  rw [printed_radii.2] at hg
  have he := error_numbers.2
  dsimp only [referenceGap] at hg
  exact ⟨by linarith [reference_low], by linarith, by linarith [reference_low]⟩

theorem SharpTube.retention_margins {R : ExchangePath epsilon (4 / 5)} (T : SharpTube R) :
    (1960/1000 : ℝ) < output (R.state 10) a ∧
      output (R.state 10) b < (1015/1000 : ℝ) := by
  have ha := abs_le.mp (T.output_bound (t := 10) (by norm_num) a)
  have hb := abs_le.mp (T.output_bound (t := 10) (by norm_num) b)
  rw [(reference_output (4/5) 10).1, printed_radii.2] at ha
  rw [(reference_output (4/5) 10).2, printed_radii.2] at hb
  have he := error_numbers.2.1
  exact ⟨by linarith [reference_high], by linarith⟩

theorem SharpTube.low_at {K : ℝ} {R : ExchangePath epsilon K} (T : SharpTube R)
    (hK : K = 1 / 25) :
    1/2 < output (R.state 10) b - output (R.state 10) a ∧
      (985/1000 : ℝ) < output (R.state 10) b ∧
      output (R.state 10) a < (475/1000 : ℝ) := by
  subst K
  exact T.return_margins

theorem SharpTube.high_at {K : ℝ} {R : ExchangePath epsilon K} (T : SharpTube R)
    (hK : K = 4 / 5) :
    (1960/1000 : ℝ) < output (R.state 10) a ∧
      output (R.state 10) b < (1015/1000 : ℝ) := by
  subst K
  exact T.retention_margins

theorem SharpTube.original_above {K : ℝ} {R : ExchangePath epsilon K} (T : SharpTube R) :
    (985/1000 : ℝ) < output (R.state 10) b := by
  have hb := abs_le.mp (T.output_bound (t := 10) (by norm_num) b)
  rw [(reference_output K 10).2, printed_radii.2] at hb
  linarith [error_numbers.2.1]

end
end MindFormal.CompanionExchange
