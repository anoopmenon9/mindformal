import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

def perturbationScale (clearance L K H:ℝ):ℝ:=
  min (1/1000000000000) (clearance*Real.exp (-2*L*H)/(8*K*H))
def innovationScale (clearance L H:ℝ):ℝ:=clearance*Real.exp (-2*L*H)/8
def gaussianScale (budget H sources allowance:ℝ):ℝ:=
  budget/Real.sqrt (2*H*Real.log (2*sources/allowance))

theorem perturbationScale_positive {clearance L K H:ℝ}
    (hc:0<clearance) (hK:0<K) (hH:0<H):0<perturbationScale clearance L K H:=by
  unfold perturbationScale
  apply lt_min (by norm_num)
  positivity

theorem innovationScale_positive {clearance L H:ℝ} (hc:0<clearance):
    0 < innovationScale clearance L H:=by unfold innovationScale;positivity

theorem perturbation_budget {clearance L K H epsilon:ℝ}
    (_hc:0<clearance) (hK:0<K) (hH:0<H)
    (he:epsilon ≤ perturbationScale clearance L K H):
    2*(K*epsilon*H+innovationScale clearance L H)*Real.exp (2*L*H) ≤ clearance/2 := by
  have hb:epsilon ≤ clearance*Real.exp (-2*L*H)/(8*K*H):=
    he.trans (min_le_right _ _)
  have hb':K*epsilon*H ≤ clearance*Real.exp (-2*L*H)/8:=by
    have hd:0<8*K*H:=by positivity
    have hh:=(le_div_iff₀ hd).mp hb
    nlinarith only [hh]
  have hx:Real.exp (-2*L*H)*Real.exp (2*L*H)=1:=by
    rw [← Real.exp_add,show -2*L*H+2*L*H=0 by ring,Real.exp_zero]
  calc
    _ ≤ 2*(clearance*Real.exp (-2*L*H)/8+innovationScale clearance L H)*
      Real.exp (2*L*H):=mul_le_mul_of_nonneg_right (by linarith only [hb']) (Real.exp_pos _).le
    _ = clearance/2*(Real.exp (-2*L*H)*Real.exp (2*L*H)):=by unfold innovationScale;ring
    _ = clearance/2:=by rw [hx];ring

theorem gaussianScale_positive {budget H sources allowance:ℝ}
    (hb:0<budget) (hH:0<H) (hM:1 ≤ sources)
    (he:0<allowance) (he1:allowance<1):0<gaussianScale budget H sources allowance:=by
  have hl:0<Real.log (2*sources/allowance):=Real.log_pos
    ((one_lt_div he).mpr (by linarith))
  unfold gaussianScale
  exact div_pos hb (Real.sqrt_pos.mpr (by positivity))

/-- Exact two-sided finite-original-source price, including the dependence
of the strictly positive amplitude on the full number of innovations.
This is the arithmetic part of the native certificate; it supplies no
state box, acquired code, correct returned label or branch event. -/
theorem gaussian_union_price {budget H sources allowance:ℝ}
    (hb:0<budget) (hH:0<H) (hM:1 ≤ sources)
    (he:0<allowance) (he1:allowance<1):
    sources*(2*Real.exp (-(budget^2/
      (2*(gaussianScale budget H sources allowance)^2*H))))=allowance := by
  have hMp:0<sources:=by linarith
  have hl:0<Real.log (2*sources/allowance):=Real.log_pos
    ((one_lt_div he).mpr (by linarith))
  have hex:-(budget^2/(2*(gaussianScale budget H sources allowance)^2*H))=
      -Real.log (2*sources/allowance):=by
    unfold gaussianScale
    rw [div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*H*Real.log (2*sources/allowance))]
    field_simp
  rw [hex,Real.exp_neg,Real.exp_log (by positivity : 0<2*sources/allowance)]
  field_simp

end
end MindFormal.A640SharedReports
