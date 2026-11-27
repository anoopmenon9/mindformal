import MindFormal.Tools.SparseAgreement.Product
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.IntermediateValue
set_option linter.style.header false

/-! Summable hazards and actual Gaussian threshold probabilities. -/

namespace MindFormal.AgreementClosure
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology BigOperators

theorem continuous_cdf_of_atomless (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Continuous (cdf ν) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf ν).rightLim_eq]
  have hz : (cdf ν).measure {x} = 0 := by rw [measure_cdf]; simp
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hz
  exact le_antisymm ((cdf ν).mono.leftLim_le le_rfl) (by linarith)

theorem exists_gaussian_threshold {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ x : ℝ, (gaussianReal 0 1).real (Iic x) = p := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have h := isPreconnected_univ.intermediate_value_Ioo
    (l₁ := atBot) (l₂ := atTop) (by simp) (by simp)
    (continuous_cdf_of_atomless (gaussianReal 0 1)).continuousOn
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) ⟨hp, hp'⟩
  obtain ⟨x, _, hx⟩ := h
  exact ⟨x, by simpa only [cdf_eq_real] using hx⟩

def rareHazard (k : ℕ) : ℝ := 1 / (k + 2 : ℝ) ^ 2

theorem rareHazard_range (k : ℕ) : 0 < rareHazard k ∧ rareHazard k < 1 := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  constructor
  · unfold rareHazard; positivity
  · rw [rareHazard, div_lt_one (by positivity)]
    nlinarith

def threshold (k : ℕ) : ℝ := Classical.choose
  (exists_gaussian_threshold (rareHazard_range k).1 (rareHazard_range k).2)

theorem threshold_mass (k : ℕ) :
    (gaussianReal 0 1).real (Iic (threshold k)) = rareHazard k :=
  Classical.choose_spec (exists_gaussian_threshold (rareHazard_range k).1 (rareHazard_range k).2)

theorem rare_product (m : ℕ) :
    SparseAgreement.survivalProduct rareHazard m = (m + 2 : ℝ) / (2 * (m + 1)) := by
  induction m with
  | zero => norm_num [SparseAgreement.survivalProduct]
  | succ m ih =>
    simp only [SparseAgreement.survivalProduct, Finset.prod_range_succ] at ih ⊢
    rw [ih]
    norm_num only [rareHazard, Nat.cast_add, Nat.cast_one]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm' : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

end
end MindFormal.AgreementClosure
