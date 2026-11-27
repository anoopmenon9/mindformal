import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
set_option linter.style.header false

/-! Deterministic survival products, including an extended logarithmic bill.
The index `k = 0` denotes the source's first block `j = 1`. -/

namespace MindFormal.SparseAgreement
noncomputable section
open Filter
open scoped BigOperators Topology ENNReal NNReal

def survivalProduct (p : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range m, (1 - p k)

theorem survivalProduct_nonneg {p : ℕ → ℝ} (hp : ∀ k, p k ≤ 1) (m : ℕ) :
    0 ≤ survivalProduct p m :=
  Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hp k)

theorem survivalProduct_le_exp (p : ℕ → ℝ) (hp : ∀ k, p k ≤ 1) (m : ℕ) :
    survivalProduct p m ≤ Real.exp (-(∑ k ∈ Finset.range m, p k)) := by
  rw [survivalProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · exact fun k _ ↦ sub_nonneg.mpr (hp k)
  · intro k _
    linarith [Real.add_one_le_exp (-p k)]

theorem survivalProduct_tendsto_zero_of_sum {p : ℕ → ℝ}
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hs : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, p k) atTop atTop) :
    Tendsto (survivalProduct p) atTop (𝓝 0) := by
  exact squeeze_zero (survivalProduct_nonneg (fun k ↦ (hp k).2))
    (survivalProduct_le_exp p (fun k ↦ (hp k).2))
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs)

theorem survivalProduct_tendsto_zero_of_one {p : ℕ → ℝ} (h : ∃ k, p k = 1) :
    Tendsto (survivalProduct p) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (k + 1)] with m hm
  symm
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (show k < m by omega)) (by simp [hk])

/-- An opportunity of probability one costs infinity. Real.log's value
at zero is deliberately not used for this endpoint. -/
def logHazard (h : ℝ) : ℝ≥0∞ :=
  if h = 1 then ⊤ else ENNReal.ofReal (-Real.log (1 - h))

theorem neg_log_nonneg {h : ℝ} (hh : 0 ≤ h) (h1 : h < 1) :
    0 ≤ -Real.log (1 - h) := by
  exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))

theorem survivalProduct_exp_log {h : ℕ → ℝ} (hh : ∀ k, h k < 1) (m : ℕ) :
    survivalProduct h m = Real.exp (-(∑ k ∈ Finset.range m, -Real.log (1 - h k))) := by
  simp only [Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  exact (Real.exp_log (sub_pos.mpr (hh k))).symm

theorem survivalProduct_zero_iff_log_sum {h : ℕ → ℝ}
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ 1) :
    Tendsto (survivalProduct h) atTop (𝓝 0) ↔ ∑' k, logHazard (h k) = ⊤ := by
  by_cases hone : ∃ k, h k = 1
  · constructor
    · intro _
      obtain ⟨k, hk⟩ := hone
      exact ENNReal.tsum_eq_top_of_eq_top ⟨k, by simp [logHazard, hk]⟩
    · intro _
      exact survivalProduct_tendsto_zero_of_one hone
  · have hlt : ∀ k, h k < 1 := fun k ↦ lt_of_le_of_ne (hh k).2
        (fun he ↦ hone ⟨k, he⟩)
    let f : ℕ → ℝ := fun k ↦ -Real.log (1 - h k)
    have hf : ∀ k, 0 ≤ f k := fun k ↦ neg_log_nonneg (hh k).1 (hlt k)
    have he : (∑' k, logHazard (h k)) =
        ∑' k, ((Real.toNNReal (f k)) : ENNReal) := by
      apply tsum_congr
      intro k
      rw [logHazard, ite_eq_right (fun he ↦ hone ⟨k, he⟩)]
      rfl
    rw [he, ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
    simp only [Real.coe_toNNReal _ (hf _)]
    constructor
    · intro hz hs
      have hl := Real.continuous_exp.continuousAt.tendsto.comp
        hs.hasSum.tendsto_sum_nat.neg
      have heq : Tendsto (survivalProduct h) atTop (𝓝 (Real.exp (-(∑' k, f k)))) := by
        simpa only [Function.comp_def, f, ← survivalProduct_exp_log hlt] using hl
      exact (Real.exp_pos _).ne' (tendsto_nhds_unique hz heq).symm
    · intro hs
      have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp hs
      have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp hd
      simpa only [Function.comp_def, f, ← survivalProduct_exp_log hlt] using hl

end
end MindFormal.SparseAgreement
