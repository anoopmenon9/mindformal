import MindFormal.Example.PageReductions.TraceSeparation
import MindFormal.Example.PageReductions.WordCalendar
set_option linter.style.header false

/-! The source's actual A4 rate conditions discharge every coefficient hold
in the finite separation proof. These are labelled reference centers. -/
namespace MindFormal.PageReductions.Fading
noncomputable section
open scoped BigOperators

theorem traceWeight_kernel {ν rate h : ℝ} (hq : Real.exp (-rate * h) = 1 / 4) (a : ℕ) :
    traceWeight ν rate h a = kernel (ν/(ν-rate)) (rate/ν) (Real.exp (-ν*h)) a := by
  unfold traceWeight kernel
  rw [hq]
  norm_num

theorem trace_center {ν rate h : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hh : 0 ≤ h)
    (hne : ν ≠ rate) (hq : Real.exp (-rate * h) = 1 / 4) (n : ℕ) (d : ℕ → Fin 3) :
    expConv rate 0 (expConv ν 0 (wordSignal n h (fun j ↦ ((d j.val).val:ℝ)/10))) (n*h) =
      digitCode (kernel (ν/(ν-rate)) (rate/ν) (Real.exp (-ν*h))) n d := by
  rw [trace_word hν hr hh hne]
  simp_rw [traceWeight_kernel hq]
  unfold digitCode
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- PAGE1 A4, including the printed 4^(-(n-1))/80 lower gap for every
pair of different finite digit histories, with no assumed code separation. -/
theorem trace_code_separation {ν rate h : ℝ} (hr : 0 < rate) (hh : 0 ≤ h)
    (hratio : 8 * rate ≤ ν) (hq : Real.exp (-rate * h) = 1 / 4)
    (n : ℕ) (d e : ℕ → Fin 3) (hne : ∃ j < n, d j ≠ e j) :
    (1/80)*(1/4:ℝ)^(n-1) ≤
      |expConv rate 0 (expConv ν 0 (wordSignal n h (fun j ↦ ((d j.val).val:ℝ)/10))) (n*h)-
        expConv rate 0 (expConv ν 0 (wordSignal n h (fun j ↦ ((e j.val).val:ℝ)/10))) (n*h)| := by
  have hν : 0 < ν := by linarith
  have hnr : rate < ν := by linarith
  have hL : 1 ≤ ν/(ν-rate) := (le_div_iff₀ (sub_pos.mpr hnr)).mpr (by linarith)
  have hr0 : 0 ≤ rate/ν := div_nonneg hr.le hν.le
  have hr8 : rate/ν ≤ 1/8 := (div_le_iff₀ hν).mpr (by linarith)
  have hv0 : 0 ≤ Real.exp (-ν*h) := (Real.exp_pos _).le
  have hv4 : Real.exp (-ν*h) ≤ 1/4 := by
    rw [← hq]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hnr.le hh]
  rw [trace_center hν hr hh hnr.ne' hq, trace_center hν hr hh hnr.ne' hq]
  exact digit_separation hL hr0 hr8 hv0 hv4 n d e hne

end
end MindFormal.PageReductions.Fading
