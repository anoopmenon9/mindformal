import MindFormal.Tools.A641Awareness.ScalarSupport

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal

def decayCurve (H : ℝ≥0) (ν a : ℝ) : C(HorizonTime (H:ℝ),ℝ) :=
  ⟨fun t ↦ a*Real.exp (-ν*t),by fun_prop⟩

theorem decayCurve_start (H : ℝ≥0) (ν a : ℝ) :
    decayCurve H ν a ⟨0,le_rfl,H.coe_nonneg⟩=a := by simp [decayCurve]

theorem decayCurve_control (H : ℝ≥0) (ν a : ℝ) (s : HorizonTime (H:ℝ)) :
    curveControl H.coe_nonneg ν (decayCurve H ν a) s=0 := by
  have hi : (∫ t in (0:ℝ)..(s:ℝ),ν*(decayCurve H ν a).IccExtend H.coe_nonneg t)=
      a-a*Real.exp (-ν*s) := by
    calc
      _=(∫ t in (0:ℝ)..(s:ℝ),ν*(a*Real.exp (-ν*t))) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le s.property.1] at ht
        change ν*(decayCurve H ν a).IccExtend H.coe_nonneg t=ν*(a*Real.exp (-ν*t))
        rw [show (decayCurve H ν a).IccExtend H.coe_nonneg t=
          decayCurve H ν a ⟨t,ht.1,ht.2.trans s.property.2⟩ from
            Set.IccExtend_val H.coe_nonneg (decayCurve H ν a) ⟨t,ht.1,ht.2.trans s.property.2⟩]
        rfl
      _=_ := by
        have hd (t : ℝ) : HasDerivAt (fun t ↦ -a*Real.exp (-ν*t))
            (ν*(a*Real.exp (-ν*t))) t := by
          convert (((hasDerivAt_id t).const_mul (-ν)).exp.const_mul (-a)) using 1 <;>
            simp only [id_eq]
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
          ((by fun_prop : Continuous (fun t : ℝ ↦ ν*(a*Real.exp (-ν*t)))).intervalIntegrable _ _)]
        simp only [mul_zero,Real.exp_zero,mul_one]
        ring
  unfold curveControl
  rw [hi]
  change (decayCurve H ν a).IccExtend H.coe_nonneg s-
    decayCurve H ν a ⟨0,le_rfl,H.coe_nonneg⟩+(a-a*Real.exp (-ν*s))=0
  rw [show (decayCurve H ν a).IccExtend H.coe_nonneg s=decayCurve H ν a s from
    Set.IccExtend_val H.coe_nonneg (decayCurve H ν a) s,decayCurve_start]
  change a*Real.exp (-ν*s)-a+(a-a*Real.exp (-ν*s))=0
  ring

end
end MindFormal.A641Awareness
