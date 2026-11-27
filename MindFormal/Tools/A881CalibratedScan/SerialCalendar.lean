import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.A881CalibratedScan
noncomputable section
open scoped BigOperators

/-- One calendar accumulates the successive costs. There is no reset or
independence convention in this definition. Native realization is separate. -/
def calendarTime (c : ℝ) (cycle : ℕ → ℝ) (k : ℕ) : ℝ :=
  c + ∑ j ∈ Finset.range k, cycle j

theorem calendar_constant (c Δ : ℝ) (cycle : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, cycle j = Δ) : calendarTime c cycle k = c + k * Δ := by
  simp only [calendarTime]
  rw [Finset.sum_congr rfl (fun j hj ↦ h j (Finset.mem_range.mp hj))]
  simp

theorem uniform_calendar_mean (c Δ : ℝ) (cycle : ℕ → ℝ) (n : ℕ)
    (hn : 0 < n) (h : ∀ j < n, cycle j = Δ) :
    (∑ k ∈ Finset.range n, calendarTime c cycle (k + 1)) / n =
      c + ((n : ℝ) + 1) * Δ / 2 ∧
      calendarTime c cycle n = c + n * Δ := by
  have sum_rank (m : ℕ) :
      (∑ k ∈ Finset.range m, ((k : ℝ) + 1)) = (m : ℝ) * (m + 1) / 2 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  constructor
  · have hc : ∀ k ∈ Finset.range n,
        calendarTime c cycle (k + 1) = c + ((k : ℝ) + 1) * Δ := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simpa using calendar_constant c Δ cycle (k + 1)
        (fun j hj ↦ h j (by omega))
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ← Finset.sum_mul, sum_rank]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp
  · exact calendar_constant c Δ cycle n h

end
end MindFormal.A881CalibratedScan
