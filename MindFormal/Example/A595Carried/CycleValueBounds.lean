import MindFormal.Example.A595Carried.CycleRecurrence
import MindFormal.Example.A595Carried.CycleFocusAlgebra

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem w_initial (b : Fin 2) : w b 0=0 := by
  unfold w
  rw [reference_initial]
  rfl

theorem w_second {t : ℝ} (ht : 0≤ t) : w 1 t=5*(1-Real.exp (-t/25)) := by
  have h := linear_step (a := 0) (b := t) (c := 1/25) (target := 5) ht (by norm_num)
    (w 1) (fun s ↦ (1/10)*reference.data.η 1*(reference.input s 1/100-(1/5)*w 1 s))
    (w_continuous 1) (fun z hz ↦ w_increment hz.1 hz.2 1) (fun s _ ↦ by
      rw [reference_eta,reference_input_second]
      norm_num
      ring)
  rw [w_initial] at h
  rw [h]
  rw [show -(1/25:ℝ)*(t-0)= -t/25 by ring]
  ring

theorem w_bounds {t : ℝ} (ht : 0≤ t) (b : Fin 2) : 0≤ w b t ∧ w b t≤ 101/20 := by
  let D := fun s ↦ assembledDrift reference.data (reference.input s) (reference.pulse s)
    (reference.state s) (.inr (.inr (.inl (0,b,()))))
  have Di : IntervalIntegrable D volume 0 t :=
    physicalGlobal_drift_coordinate_integrable reference _ le_rfl ht
  have inc (a : ℝ) (ha : a∈Icc 0 t) : w b t-w b a=∫ s in a..t,D s := by
    have h := physicalGlobal_increment reference (.inr (.inr (.inl (0,b,())))) rfl ha.1 ha.2
    have hd (s : ℝ) : reference.driver s.toNNReal (.inr (.inr (.inl (0,b,()))))=0 := rfl
    rw [hd,hd,sub_self,add_zero] at h
    exact h
  have hη : 0≤ reference.data.η b := by rw [reference_eta]; split_ifs <;> norm_num
  have form (s : ℝ) (hs : s∈Icc 0 t) :
      D s=(1/10)*reference.data.η b*(reference.input s b/100-(1/5)*w b s) := by
    dsimp only [D]
    rw [reference_value_drift hs.1,reference_residual hs.1]
    rfl
  constructor
  · apply integral_lower ht (w b) D (w_continuous b) Di inc (by rw [w_initial])
    intro s hs hw
    rw [form s hs]
    have hi := (reference_input_bounds s b).1
    apply mul_nonneg (mul_nonneg (by norm_num) hη)
    linarith
  · apply integral_upper ht (w b) D (w_continuous b) Di inc (by rw [w_initial]; norm_num)
    intro s hs hw
    rw [form s hs]
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hη)
    linarith [(reference_input_bounds s b).2]

end
end MindFormal.A595Carried.Cycle
