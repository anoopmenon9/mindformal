import MindFormal.Chapters.Ch11.A630PaperPrograms.Certificates

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open Set

/-- 25.10.4. P: one member's fixed allowance p and a positive requested
tolerance below one; J counts every primitive after its prepared start.
H: 0<p<1 only for the printed logarithmic form. C: precisely the lengths
for which the product certificate reaches that tolerance, and the simpler
sufficient Jp budget. At p=0 every length satisfies it; at p=1 only the
empty execution does. Neither p nor a noise amplitude is selected anew
as J grows. Failure of this sufficient certificate is not a lower bound
on actual accuracy, and no necessity for actual success is asserted. -/
@[clause "25.10" 4]
theorem result_25_10_4_L635 (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (∀ p ∈ Ioo (0 : ℝ) 1, ∀ J : ℕ,
      (1 - (1 - p)^J ≤ ε ↔ (J : ℝ) ≤ Real.log (1 - ε) / Real.log (1 - p))) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, ∀ J : ℕ, (J : ℝ) * p ≤ ε → 1 - (1 - p)^J ≤ ε) ∧
    (∀ J : ℕ, 1 - (1 - (0 : ℝ))^J ≤ ε) ∧
    (∀ J : ℕ, 1 - (1 - (1 : ℝ))^J ≤ ε ↔ J = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp J
    have hbase : 0 < 1 - p := sub_pos.mpr hp.2
    have hlog : Real.log (1 - p) < 0 := Real.log_neg hbase (by linarith [hp.1])
    have he : 0 < 1 - ε := sub_pos.mpr hε.2
    rw [le_div_iff_of_neg hlog]
    have hi := Real.log_le_log_iff he (pow_pos hbase J)
    rw [Real.log_pow] at hi
    constructor <;> intro h
    · exact hi.mpr (by linarith)
    · have hh := hi.mp h
      linarith
  · intro p hp J hJ
    exact (fixed_error_budget hp J).trans hJ
  · intro J; simpa using hε.1.le
  · intro J
    cases J with
    | zero => simp [hε.1.le]
    | succ J =>
      simp only [sub_self, zero_pow (Nat.succ_ne_zero J), sub_zero,
        Nat.succ_ne_zero, iff_false]
      exact not_le_of_gt hε.2

end
end MindFormal.A630PaperPrograms
