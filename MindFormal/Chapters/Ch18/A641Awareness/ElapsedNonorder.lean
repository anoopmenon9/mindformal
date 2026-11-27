import MindTag
import MindFormal.Example.A641Awareness.ScalarSupport

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- More elapsed time neither preserves nor reverses actual membership:
on a positive-probability event the same native content enters and then
leaves the positive bar. The instance has nonconstant gain, unequal III
rates, all positive original innovations and actual IV/V histories with
strict-past returned primary input. No writer or native mode is held. -/
@[clause "23.6" 60]
theorem result_23_6_60_L645 {Ω : Type*} [MeasurableSpace Ω]
    (P : ZeroTargets.Parameters) (G : EquationGround Ω ZeroTargets.Coord)
    (hG : CompletedEquationGround G) (v : Fin 2 → ℝ) (hP : P.awareness=1) :
    0<G.μ {ω |
      mindActivity ((ZeroTargets.global P G hG 0 v ω).state 0) 0<P.awareness ∧
      (P.awareness:ℝ) ≤ mindActivity ((ZeroTargets.global P G hG 0 v ω).state 1) 0 ∧
      mindActivity ((ZeroTargets.global P G hG 0 v ω).state 2) 0<P.awareness} := by
  rw [hP]
  norm_num only [NNReal.coe_one]
  let x : C(HorizonTime (2:ℝ),ℝ) := ⟨fun t ↦ 4*(t:ℝ)*(2-t),by fun_prop⟩
  have hx : ∀ t,0≤x t := fun t ↦
    mul_nonneg (mul_nonneg (by norm_num) t.property.1) (sub_nonneg.mpr t.property.2)
  have hp := ZeroTargets.curve_positive_mass P G hG 0 v 2 x hx (by norm_num [x])
    (δ:=1/8) (by norm_num)
  apply hp.trans_le (measure_mono ?_)
  intro ω hω
  have h₁ := (abs_le.mp (hω ⟨1,by norm_num,by norm_num⟩)).1
  have h₂ := (abs_le.mp (hω ⟨2,by norm_num,le_rfl⟩)).2
  norm_num [x] at h₁ h₂
  refine ⟨?_,by linarith,by linarith⟩
  rw [ZeroTargets.global_start]
  norm_num [ZeroTargets.start,mindActivity]

end
end MindFormal.A641Awareness
