import MindFormal.Tools.A695LogicPaper.SecurityRejection
import Mathlib.Data.Nat.Log

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram

def bitCount (Q : ℕ) : ℕ := Nat.clog 2 Q

noncomputable def rejectionPrice (Q attempts : ℕ) : ℝ :=
  (1-(Q : ℝ)/(2 : ℝ)^bitCount Q)^attempts

theorem bitCount_bounds (Q : ℕ) (hQ : 1<Q) :
    0<bitCount Q ∧ Q≤2^bitCount Q ∧ 2^bitCount Q<2*Q := by
  have hp := Nat.clog_pos (by omega : 1<(2 : ℕ)) hQ
  have hu := Nat.le_pow_clog (by omega : 1<(2 : ℕ)) Q
  have hl := Nat.pow_pred_clog_lt_self (by omega : 1<(2 : ℕ)) hQ
  have he : Nat.clog 2 Q=(Nat.clog 2 Q).pred+1 := (Nat.succ_pred_eq_of_pos hp).symm
  refine ⟨hp,hu,?_⟩
  change 2^(Nat.clog 2 Q)<2*Q
  rw [he,pow_succ]
  omega

theorem rejectionPrice_eq (Q attempts : ℕ) (hQ : 1<Q) :
    rejectionCount Q (2^bitCount Q) attempts/(2^bitCount Q : ℕ)^attempts=
      rejectionPrice Q attempts := by
  have hD : 0<(2 : ℕ)^bitCount Q := by positivity
  have hh := rejection_probability Q (2^bitCount Q) attempts (bitCount_bounds Q hQ).2.1 hD
  simpa only [rejectionPrice,Nat.cast_pow,Nat.cast_ofNat] using hh

/-- CRS.6's exact no-acceptance probability and conservative geometric
bound, with the bit width proved to be the ceiling binary logarithm. -/
theorem rejectionPrice_le (Q attempts : ℕ) (hQ : 1<Q) :
    0≤rejectionPrice Q attempts ∧ rejectionPrice Q attempts≤(1/2 : ℝ)^attempts := by
  have hb := bitCount_bounds Q hQ
  have hD : (0 : ℝ)<(2 : ℝ)^bitCount Q := by positivity
  have hQD : (Q : ℝ)≤(2 : ℝ)^bitCount Q := by exact_mod_cast hb.2.1
  have hDQ : (2 : ℝ)^bitCount Q<2*(Q : ℝ) := by exact_mod_cast hb.2.2
  have hnonneg : 0≤1-(Q : ℝ)/(2 : ℝ)^bitCount Q := by
    apply sub_nonneg.mpr
    exact (div_le_one hD).mpr hQD
  have hhalf : 1-(Q : ℝ)/(2 : ℝ)^bitCount Q≤1/2 := by
    have hh : (1/2 : ℝ)≤(Q : ℝ)/(2 : ℝ)^bitCount Q :=
      (le_div_iff₀ hD).mpr (by linarith)
    linarith
  exact ⟨pow_nonneg hnonneg _,by unfold rejectionPrice; gcongr⟩

theorem dyadic_no_rejection (digits attempts : ℕ) (hr : 0<attempts) :
    rejectionPrice (2^digits) attempts=0 := by
  have hD : (2 : ℝ)^digits≠0 := by positivity
  simp [rejectionPrice,bitCount,Nat.clog_pow 2 digits (by omega),hD,hr.ne']

theorem unit_grid_no_draw : bitCount 1=0 := by simp [bitCount]

end MindFormal.A695LogicPaper.SecurityProgram
