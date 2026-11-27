import MindFormal.Tools.SequentialEvents
set_option linter.style.header false

namespace MindFormal.PolicyTests
noncomputable section
open Set MeasureTheory
open scoped BigOperators

theorem path_reach {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (edge : ℕ → Set Ω)
    (p : ℕ → ℝ) (d : ℕ) (hp : ∀ k < d, 0 ≤ p k)
    (hedge : ∀ k < d, p k ≤ conditionalSuccess μ edge k) :
    (∏ k ∈ Finset.range d, p k) ≤ μ.real (prefixEvent edge d) := by
  rw [prefix_probability]
  exact Finset.prod_le_prod₀ (fun k hk ↦ hp k (Finset.mem_range.mp hk))
    (fun k hk ↦ hedge k (Finset.mem_range.mp hk))

/-- The block premise is conditional on the complete past of failures,
including any retained native state. No independence is used. -/
theorem no_visit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (visit : ℕ → Set Ω)
    {p : ℝ} (hp : p ∈ Icc 0 1) (R : ℕ)
    (opportunity : ∀ k < R, μ.real (prefixEvent (fun j ↦ (visit j)ᶜ) (k + 1)) ≤
      (1 - p) * μ.real (prefixEvent (fun j ↦ (visit j)ᶜ) k)) :
    μ.real (prefixEvent (fun j ↦ (visit j)ᶜ) R) ≤ (1 - p) ^ R := by
  induction R with
  | zero => simp [prefixEvent]
  | succ R ih =>
    calc
      _ ≤ (1 - p) * μ.real (prefixEvent (fun j ↦ (visit j)ᶜ) R) := opportunity R (by omega)
      _ ≤ (1 - p) * (1 - p) ^ R := mul_le_mul_of_nonneg_left
        (ih (fun k hk ↦ opportunity k (by omega))) (by linarith [hp.2])
      _ = _ := by rw [pow_succ]; ring

/-- The entry's conditional opportunity is a lower bound on success
given all previous failures. The failure recursion is derived here. -/
theorem no_visit_conditional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (visit : ℕ → Set Ω)
    {p : ℝ} (hp : p ∈ Icc 0 1) (R : ℕ)
    (hm : ∀ k < R, MeasurableSet (visit k))
    (opportunity : ∀ k < R, μ.real (prefixEvent (fun j ↦ (visit j)ᶜ) k) ≠ 0 →
      p ≤ μ.real (prefixEvent (fun j ↦ (visit j)ᶜ) k ∩ visit k) /
        μ.real (prefixEvent (fun j ↦ (visit j)ᶜ) k)) :
    μ.real (prefixEvent (fun j ↦ (visit j)ᶜ) R) ≤ (1 - p) ^ R := by
  apply no_visit μ visit hp R ?_
  intro k hk
  let F := prefixEvent (fun j ↦ (visit j)ᶜ) k
  have he := measureReal_inter_add_sdiff (μ := μ) (s := F) (hm k hk)
  change μ.real (F \ visit k) ≤ (1 - p) * μ.real F
  by_cases hz : μ.real F = 0
  · have hzero := (measureReal_mono (μ := μ) (Set.sdiff_subset (s := F) (t := visit k)))
    rw [hz] at hzero ⊢
    simpa using hzero
  · have hpos : 0 < μ.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
    have hs := (le_div_iff₀ hpos).mp (opportunity k hk hz)
    linarith

theorem coverage_union {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (miss : I → Set Ω) {p : ℝ} (R : ℕ)
    (hb : ∀ i, μ.real (miss i) ≤ (1 - p) ^ R) :
    μ.real (⋃ i, miss i) ≤ Fintype.card I * (1 - p) ^ R := by
  calc
    _ ≤ ∑ i, μ.real (miss i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, (1 - p) ^ R := Finset.sum_le_sum fun i _ ↦ hb i
    _ = _ := by simp [nsmul_eq_mul]

end
end MindFormal.PolicyTests
