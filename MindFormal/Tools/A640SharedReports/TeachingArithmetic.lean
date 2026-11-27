import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

def doseThreshold (winf w0 req E:ℝ) : ℝ := Real.log ((winf-w0)/(winf-req-E))
def rowLower (winf w0 E dose:ℝ) : ℝ := winf-(winf-w0)*Real.exp (-dose)-E

theorem dose_threshold {winf w0 req E dose:ℝ}
    (h0:w0<req+E) (hgap:req+E<winf)
    (hd:doseThreshold winf w0 req E ≤ dose) : req ≤ rowLower winf w0 E dose := by
  have hden:0<winf-req-E:=by linarith
  have hnum:0<winf-w0:=by linarith
  have hinv:Real.log ((winf-req-E)/(winf-w0))=
      -Real.log ((winf-w0)/(winf-req-E)) := by
    rw [show (winf-req-E)/(winf-w0)=((winf-w0)/(winf-req-E))⁻¹ by rw [inv_div],Real.log_inv]
  have he:Real.exp (-dose) ≤ (winf-req-E)/(winf-w0) := by
    rw [← Real.exp_log (div_pos hden hnum)]
    apply Real.exp_le_exp.mpr
    unfold doseThreshold at hd
    rw [hinv]
    linarith
  have hh:=(le_div_iff₀ hnum).mp he
  unfold rowLower
  nlinarith only [hh]

theorem dose_threshold_positive {winf w0 req E:ℝ} (h0:w0<req+E) (hgap:req+E<winf) :
    0<doseThreshold winf w0 req E := by
  unfold doseThreshold
  apply Real.log_pos
  rw [one_lt_div (by linarith:0<winf-req-E)]
  linarith

/-- Losing the positive gap invalidates this lower certificate for every
finite nonnegative dose; the entering-row restriction is essential. -/
theorem nonpositive_gap {winf w0 req E dose:ℝ} (h0:w0<req+E)
    (hgap:winf ≤ req+E) (hd:0 ≤ dose) : rowLower winf w0 E dose<req := by
  have he:0<Real.exp (-dose):=Real.exp_pos _
  have he1:Real.exp (-dose) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
  have h1:=mul_pos (by linarith:0<req+E-w0) he
  have h2:=mul_nonneg (by linarith:0 ≤ req+E-winf) (by linarith:0 ≤ 1-Real.exp (-dose))
  unfold rowLower
  nlinarith only [h1,h2]

theorem lesson_ceil {dose omega duration:ℝ} (ho:0<omega) (hd:0<duration) :
    dose ≤ (⌈dose/(omega*duration)⌉₊:ℝ)*omega*duration := by
  have hh:=Nat.le_ceil (dose/(omega*duration))
  have hp:0<omega*duration:=mul_pos ho hd
  have hi:=(div_le_iff₀ hp).mp hh
  nlinarith only [hi]

/-- Complete query ReLU branch. The remaining input may be signed; the
strict test itself makes the useful raw support positive. -/
theorem query_share {req cue other Hcomp theta useful rest:ℝ}
    (ht0:0<theta) (ht1:theta<1) (hc:0<Hcomp)
    (hr:Hcomp ≥ rest) (hrest:0<rest)
    (huse:req*cue+other ≤ useful)
    (hmargin:theta*Hcomp/(1-theta)<req*cue+other) :
    theta<max useful 0/(max useful 0+rest) := by
  have hθ:0<1-theta:=by linarith
  have hpos:0<useful:=lt_of_lt_of_le (lt_trans (by positivity) hmargin) huse
  rw [max_eq_left hpos.le]
  have hp:0<useful+rest:=add_pos hpos hrest
  rw [lt_div_iff₀ hp]
  have hraw:theta*Hcomp<useful*(1-theta):=
    (div_lt_iff₀ hθ).mp (hmargin.trans_le huse)
  have hpool:=mul_le_mul_of_nonneg_left hr ht0.le
  nlinarith only [hraw,hpool]
end
end MindFormal.A640SharedReports
