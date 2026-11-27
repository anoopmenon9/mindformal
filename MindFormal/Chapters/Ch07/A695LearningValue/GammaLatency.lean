import MindFormal.Tools.A695LearningValue.Polylog
import MindFormal.Chapters.Ch07.RateSpectra
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Real
open scoped BigOperators

/-- The latency excess in the named single-deficit population corner. -/
def gammaLatency (p b z ν N : ℝ) : ℝ :=
  ∫ γ in Ioi (0 : ℝ), (-Real.log (1 - z * Real.exp (-(γ * N))) / ν) * gammaDensity p b γ

def latencyTerm (p b z N : ℝ) (n : ℕ) : ℝ :=
  z ^ (n + 1) / (n + 1 : ℝ) * (b / (b + (n + 1 : ℝ) * N)) ^ p

theorem latencyTerm_summable {p b z N : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hz0 : 0 ≤ z) (hz1 : z < 1) (hN : 0 ≤ N) : Summable (latencyTerm p b z N) := by
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |z| < 1 by rwa [abs_of_nonneg hz0])).summable
  apply Summable.of_nonneg_of_le (fun n ↦ by dsimp [latencyTerm]; positivity) _ hs
  intro n
  have hbase : b / (b + (n + 1 : ℝ) * N) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < b + (n + 1 : ℝ) * N)).mpr
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hN)
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (by positivity) hbase hp.le)

/-- Positive logarithm expansion and an integrable geometric majorant
justify the Gamma average; the Laplace identity is the installed exact
Gamma integral at each integer multiple of the exposure count. -/
theorem gammaLatency_series {p b z ν N : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hz0 : 0 < z) (hz1 : z < 1) (hN : 0 ≤ N) :
    gammaLatency p b z ν N = (1 / ν) * ∑' n, latencyTerm p b z N n := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℝ := fun n γ ↦ z ^ (n + 1) / (n + 1 : ℝ) *
    (Real.exp (-(γ * ((n + 1 : ℝ) * N))) * gammaDensity p b γ)
  have hi (n : ℕ) : Integrable (F n) μ := by
    have hg := gamma_laplace hp hb (show 0 ≤ (n + 1 : ℝ) * N by positivity)
    have hne : (b / (b + (n + 1 : ℝ) * N)) ^ p ≠ 0 := (by positivity :
      0 < (b / (b + (n + 1 : ℝ) * N)) ^ p).ne'
    exact (integrableOn_of_integral_ne_zero (hg.trans_ne hne)).const_mul _
  have hn (n : ℕ) : ∀ᵐ γ ∂μ, 0 ≤ F n γ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
    have hγ0 : 0 ≤ γ := le_of_lt hγ
    dsimp [F, gammaDensity]
    exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (by positivity) (Real.Gamma_pos_of_pos hp).le))
  have he (n : ℕ) : (∫ γ, F n γ ∂μ) = latencyTerm p b z N n := by
    dsimp [F, μ, latencyTerm]
    rw [integral_const_mul, gamma_laplace hp hb (by positivity)]
  have hs : Summable (fun n ↦ ∫ γ, ‖F n γ‖ ∂μ) := by
    have he' (n : ℕ) : (∫ γ, ‖F n γ‖ ∂μ) = latencyTerm p b z N n := by
      rw [← he n]
      exact integral_congr_ae ((hn n).mono fun _ h ↦ Real.norm_of_nonneg h)
    simp_rw [he']
    exact latencyTerm_summable hp hb hz0.le hz1 hN
  have point : ∀ γ ∈ Ioi (0 : ℝ), (∑' n, F n γ) =
      -Real.log (1 - z * Real.exp (-(γ * N))) * gammaDensity p b γ := by
    intro γ hγ
    have hexp : Real.exp (-(γ * N)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt hγ) hN))
    have hx0 : 0 ≤ z * Real.exp (-(γ * N)) := by positivity
    have hx1 : z * Real.exp (-(γ * N)) < 1 :=
      (mul_le_of_le_one_right hz0.le hexp).trans_lt hz1
    have hh := (Real.hasSum_pow_div_log_of_abs_lt_one
      (show |z * Real.exp (-(γ * N))| < 1 by rwa [abs_of_nonneg hx0])).mul_right
        (gammaDensity p b γ)
    convert hh.tsum_eq using 1
    apply tsum_congr
    intro n
    dsimp [F]
    have hep : Real.exp (-(γ * N)) ^ (n + 1) =
        Real.exp (-(γ * ((n + 1 : ℝ) * N))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, hep]
    ring
  calc
    gammaLatency p b z ν N = (1 / ν) * ∫ γ,
        -Real.log (1 - z * Real.exp (-(γ * N))) * gammaDensity p b γ ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with γ
      ring
    _ = (1 / ν) * ∫ γ, ∑' n, F n γ ∂μ := by
      congr 1
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
        fun γ hγ ↦ (point γ hγ).symm)
    _ = (1 / ν) * ∑' n, latencyTerm p b z N n := by
      rw [← integral_tsum_of_summable_integral_norm hi hs]
      simp_rw [he]

theorem latencyTerm_remainder {p b z N : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hz : 0 ≤ z) (hN : 0 < N) (n : ℕ) :
    0 ≤ b ^ p / N ^ p * (z ^ (n + 1) / (n + 1 : ℝ) ^ (p + 1)) -
      latencyTerm p b z N n ∧
    b ^ p / N ^ p * (z ^ (n + 1) / (n + 1 : ℝ) ^ (p + 1)) -
      latencyTerm p b z N n ≤
      p * b ^ (p + 1) / N ^ (p + 1) *
        (z ^ (n + 1) / (n + 1 : ℝ) ^ (p + 2)) := by
  let m : ℝ := n + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hw : 0 ≤ z ^ (n + 1) / m := by positivity
  have h := shifted_power_remainder hp hb (mul_pos hm hN)
  have hlead : z ^ (n + 1) / m * (b / (m * N)) ^ p =
      b ^ p / N ^ p * (z ^ (n + 1) / m ^ (p + 1)) := by
    rw [Real.div_rpow hb.le (mul_pos hm hN).le, Real.mul_rpow hm.le hN.le,
      Real.rpow_add hm, Real.rpow_one]
    field
  have herr : z ^ (n + 1) / m * (p * b ^ (p + 1) / (m * N) ^ (p + 1)) =
      p * b ^ (p + 1) / N ^ (p + 1) * (z ^ (n + 1) / m ^ (p + 2)) := by
    rw [Real.mul_rpow hm.le hN.le,
      show p + 2 = (p + 1) + 1 by ring, Real.rpow_add hm (p + 1) 1, Real.rpow_one]
    field
  constructor
  · rw [← hlead]
    change 0 ≤ z ^ (n + 1) / m * (b / (m * N)) ^ p -
      z ^ (n + 1) / m * (b / (b + m * N)) ^ p
    nlinarith [mul_nonneg hw h.1]
  · rw [← hlead, ← herr]
    change z ^ (n + 1) / m * (b / (m * N)) ^ p -
      z ^ (n + 1) / m * (b / (b + m * N)) ^ p ≤ _
    nlinarith [mul_le_mul_of_nonneg_left h.2 hw]

theorem gammaLatency_error {p b z ν N : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hz0 : 0 < z) (hz1 : z < 1) (hν : 0 < ν) (hN : 1 ≤ N) :
    |gammaLatency p b z ν N - b ^ p * polylog (p + 1) z / (ν * N ^ p)| ≤
      p * b ^ (p + 1) * polylog (p + 2) z / (ν * N ^ (p + 1)) := by
  have hN0 : 0 < N := by linarith
  let L : ℕ → ℝ := fun n ↦ b ^ p / N ^ p * (z ^ (n + 1) / (n + 1 : ℝ) ^ (p + 1))
  let R : ℕ → ℝ := fun n ↦ p * b ^ (p + 1) / N ^ (p + 1) *
    (z ^ (n + 1) / (n + 1 : ℝ) ^ (p + 2))
  have hL : Summable L :=
    (polylog_summable hz0.le hz1 (show 0 ≤ p + 1 by linarith)).mul_left _
  have hR : Summable R :=
    (polylog_summable hz0.le hz1 (show 0 ≤ p + 2 by linarith)).mul_left _
  have hT := latencyTerm_summable hp hb hz0.le hz1 hN0.le
  have hpoint := latencyTerm_remainder hp hb hz0.le hN0
  have hnon : 0 ≤ ∑' n, (L n - latencyTerm p b z N n) := tsum_nonneg fun n ↦ (hpoint n).1
  have hbound : (∑' n, (L n - latencyTerm p b z N n)) ≤ ∑' n, R n :=
    (hL.sub hT).tsum_le_tsum (fun n ↦ (hpoint n).2) hR
  rw [hL.tsum_sub hT] at hnon hbound
  have hLeq : (∑' n, L n) = b ^ p / N ^ p * polylog (p + 1) z :=
    tsum_mul_left
  have hReq : (∑' n, R n) = p * b ^ (p + 1) / N ^ (p + 1) * polylog (p + 2) z :=
    tsum_mul_left
  rw [hLeq] at hnon hbound
  rw [hReq] at hbound
  rw [gammaLatency_series hp hb hz0 hz1 hN0.le]
  have hdiff : (1 / ν) * (∑' n, latencyTerm p b z N n) -
      b ^ p * polylog (p + 1) z / (ν * N ^ p) =
      -(b ^ p / N ^ p * polylog (p + 1) z - ∑' n, latencyTerm p b z N n) / ν := by ring
  rw [hdiff, abs_div, abs_neg, abs_of_nonneg hnon, abs_of_pos hν]
  exact (div_le_div_of_nonneg_right hbound hν.le).trans_eq (by ring)

/-- P: 12.30.12 / RC10.13. H: the printed single-deficit Gamma population,
positive shape/rate/query rate, 0<z<1 and N>=1. C: the exact mean latency
excess, its convergent polylog constants and the complete explicit power
remainder. The logarithmic read is averaged itself, using positive terms
and an integrable geometric majorant. No mean recall is relabelled as
latency, and no activity, link or race outside this named corner is held
without the source's declared calibration. -/
@[clause "12.30" 12]
theorem result_12_30_12_L698 {p b z ν N : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hz0 : 0 < z) (hz1 : z < 1) (hν : 0 < ν) (hN : 1 ≤ N) :
    gammaLatency p b z ν N = (1 / ν) * ∑' n, latencyTerm p b z N n ∧
    Summable (fun n : ℕ ↦ z ^ (n + 1) / (n + 1 : ℝ) ^ (p + 1)) ∧
    Summable (fun n : ℕ ↦ z ^ (n + 1) / (n + 1 : ℝ) ^ (p + 2)) ∧
    |gammaLatency p b z ν N - b ^ p * polylog (p + 1) z / (ν * N ^ p)| ≤
      p * b ^ (p + 1) * polylog (p + 2) z / (ν * N ^ (p + 1)) :=
  ⟨gammaLatency_series hp hb hz0 hz1 (by linarith),
    polylog_summable hz0.le hz1 (by linarith),
    polylog_summable hz0.le hz1 (by linarith), gammaLatency_error hp hb hz0 hz1 hν hN⟩

end
end MindFormal.A695LearningValue
