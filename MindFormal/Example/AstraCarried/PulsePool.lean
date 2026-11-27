import MindFormal.Equations.Basic

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- A finite world pulse uses one fixed amplitude at each selected port.
The remaining raw input is retained in every receiver, including outsiders. -/
def pulseInputs (S : Finset C) (U : ℝ) (r : C → ℝ) (i : C) : ℝ :=
  max ((if i ∈ S then U else 0) + r i) 0

omit [Fintype C] in
theorem pulseInputs_bounds (S : Finset C) {U B : ℝ} (hB : 0 ≤ B)
    (hU : B ≤ U) (r : C → ℝ) (hr : ∀ i, |r i| ≤ B) (i : C) :
    (if i ∈ S then U - B else 0) ≤ pulseInputs S U r i ∧
      pulseInputs S U r i ≤ (if i ∈ S then U else 0) + B := by
  have hi := abs_le.mp (hr i)
  by_cases h : i ∈ S
  · simp only [pulseInputs, h, ite_true]
    exact ⟨(by linarith : U - B ≤ U + r i).trans (le_max_left _ _),
      max_le (by linarith) (by linarith)⟩
  · simp only [pulseInputs, h, ite_false, zero_add]
    exact ⟨le_max_right _ _, max_le hi.2 hB⟩

/-- Pool bounds include all transformed receivers; signed residuals are
bounded before clipping. They are uniform over the moving cue activities. -/
theorem pulsePool_bounds (S : Finset C) {σ U B : ℝ} (hσ : 0 ≤ σ)
    (hB : 0 ≤ B) (hU : B ≤ U) (r : C → ℝ) (hr : ∀ i, |r i| ≤ B) :
    (S.card : ℝ) * (U - B) ≤ pool σ (pulseInputs S U r) ∧
      pool σ (pulseInputs S U r) ≤ σ + S.card * U + Fintype.card C * B := by
  have hl := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ (pulseInputs_bounds S hB hU r hr i).1)
  have hu := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ (pulseInputs_bounds S hB hU r hr i).2)
  simp only [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul] at hl
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem_eq, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hu
  constructor <;> unfold pool <;> linarith

/-- Explicit inequalities for a finite physical pulse. No activity is
held during the pulse and every outside transformed input is charged. -/
theorem pulseTarget_bounds (S : Finset C) {σ g U B lo hi : ℝ}
    (hσ : 0 < σ) (hg : 0 ≤ g) (hB : 0 ≤ B) (hU : B ≤ U)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hlow : (lo + g) * (σ + S.card * U + Fintype.card C * B) ≤ U - B)
    (hupp : U + B ≤ (hi + g) * (S.card * (U - B)))
    (hzero : B ≤ g * (S.card * (U - B)))
    (r : C → ℝ) (hr : ∀ i, |r i| ≤ B) :
    (∀ i ∈ S, normalizedTarget σ g (pulseInputs S U r) i ∈ Set.Icc lo hi) ∧
    (∀ i ∉ S, normalizedTarget σ g (pulseInputs S U r) i = 0) := by
  have hp := pool_pos σ (pulseInputs S U r) hσ (fun _ ↦ le_max_right _ _)
  have hb := pulsePool_bounds S hσ.le hB hU r hr
  constructor
  · intro i hiS
    have hj := pulseInputs_bounds S hB hU r hr i
    simp only [hiS, ite_true] at hj
    have hl : lo + g ≤ pulseInputs S U r i / pool σ (pulseInputs S U r) := by
      apply (le_div_iff₀ hp).mpr
      exact (mul_le_mul_of_nonneg_left hb.2 (add_nonneg hlo hg)).trans (hlow.trans hj.1)
    have hu : pulseInputs S U r i / pool σ (pulseInputs S U r) ≤ hi + g := by
      apply (div_le_iff₀ hp).mpr
      exact hj.2.trans (hupp.trans
        (mul_le_mul_of_nonneg_left hb.1 (add_nonneg hhi hg)))
    exact ⟨(by linarith : lo ≤ pulseInputs S U r i / pool σ (pulseInputs S U r) - g).trans
      (le_max_left _ _), max_le (by linarith) hhi⟩
  · intro i hiS
    have hj := (pulseInputs_bounds S hB hU r hr i).2
    simp only [hiS, ite_false, zero_add] at hj
    apply max_eq_right
    have hu : pulseInputs S U r i / pool σ (pulseInputs S U r) ≤ g := by
      apply (div_le_iff₀ hp).mpr
      exact hj.trans (hzero.trans (mul_le_mul_of_nonneg_left hb.1 hg))
    linarith

end
end MindFormal.AstraCarried
