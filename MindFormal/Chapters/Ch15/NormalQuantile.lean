import MindFormal.Chapters.Ch15.GaussianMargins
import Mathlib.Topology.Order.IntermediateValue
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Function
open scoped NNReal ENNReal

/-- No Gaussian atom means the normal cdf has no left jump. -/
theorem normalCDF_continuous : Continuous normalCDF := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (monotone_cdf (gaussianReal 0 1)).continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf (gaussianReal 0 1)).rightLim_eq]
  have hs := (cdf (gaussianReal 0 1)).measure_singleton x
  rw [measure_cdf, measure_singleton] at hs
  have hz := ENNReal.ofReal_eq_zero.mp hs.symm
  exact le_antisymm ((monotone_cdf (gaussianReal 0 1)).leftLim_le le_rfl)
    (by linarith)

/-- The inverse cdf is constructed at every interior probability. -/
theorem normal_quantile_exists {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ q, normalCDF q = p := by
  have h := isPreconnected_univ.intermediate_value_Ioo (s := (univ : Set ℝ))
    (l₁ := atBot) (l₂ := atTop) (by simp) (by simp) normalCDF_continuous.continuousOn
    (tendsto_cdf_atBot (gaussianReal 0 1)) (tendsto_cdf_atTop (gaussianReal 0 1)) hp
  obtain ⟨q,_,hq⟩ := h
  exact ⟨q,hq⟩

def normalQuantile (p : ℝ) : ℝ :=
  if hp : p ∈ Ioo (0 : ℝ) 1 then (normal_quantile_exists hp).choose else 0

theorem normal_quantile_spec {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    normalCDF (normalQuantile p) = p := by
  rw [normalQuantile, dite_eq_left hp]
  exact (normal_quantile_exists hp).choose_spec

theorem normalCDF_neg (x : ℝ) : normalCDF (-x) = 1 - normalCDF x := by
  have h := gaussian_positive_chance
    (gaussianReal_sub_const (HasLaw.id (μ := gaussianReal 0 1)) x)
    (by norm_num : (1 : ℝ≥0) ≠ 0)
  have he : {z : ℝ | 0 < id z - x} = Ioi x := by
    ext z
    change 0 < z - x ↔ x < z
    exact sub_pos
  rw [he] at h
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one] at h
  have hs := probReal_add_probReal_compl (μ := gaussianReal 0 1)
    (measurableSet_Ioi : MeasurableSet (Ioi x))
  rw [compl_Ioi, h, ← cdf_eq_real] at hs
  change normalCDF (-x) + normalCDF x = 1 at hs
  linarith

/-- TX1.11's median band. A supplied crossing is merely the point being
bounded; this theorem does not assume existence, uniqueness or monotonicity
of the actual response curve. The probability enclosures are derived by the
full-run application before this algebraic lemma is used. -/
theorem median_crossing_band {p p0 intercept slope spread error epsilon actual : ℝ}
    (hs : 0 < slope) (hv : 0 < spread)
    (hep : 0 ≤ epsilon) (hehalf : epsilon < 1 / 2)
    (lower : normalCDF ((intercept - slope * (p - p0) - error) / spread) - epsilon ≤ actual)
    (upper : actual ≤ normalCDF ((intercept - slope * (p - p0) + error) / spread) + epsilon)
    (crossing : actual = 1 / 2) :
    |p-affinePriceZero p0 intercept slope| ≤
      (error + spread * normalQuantile (1/2+epsilon)) / slope := by
  let q := normalQuantile (1/2+epsilon)
  have hq : normalCDF q = 1/2+epsilon := normal_quantile_spec (by
    constructor <;> linarith)
  have hnq := normalCDF_neg q
  rw [hq] at hnq
  have hu : (intercept-slope*(p-p0)-error)/spread ≤ q := by
    apply normalCDF_strictMono.le_iff_le.mp
    rw [hq]
    linarith
  have hl : -q ≤ (intercept-slope*(p-p0)+error)/spread := by
    apply normalCDF_strictMono.le_iff_le.mp
    rw [hnq]
    linarith
  rw [div_le_iff₀ hv] at hu
  rw [le_div_iff₀ hv] at hl
  rw [abs_le]
  unfold affinePriceZero
  have hd := div_mul_cancel₀ intercept hs.ne'
  constructor
  · rw [← neg_div, div_le_iff₀ hs]
    nlinarith
  · rw [le_div_iff₀ hs]
    nlinarith

end
end MindFormal.Transactions
