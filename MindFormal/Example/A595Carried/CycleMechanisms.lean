import MindFormal.Example.A595Carried.CycleValueBounds
import MindFormal.Example.A595Carried.CycleFocus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem first_value {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    w 0 t=(101/20)*(1-Real.exp (-t/50)) := by
  have h := w_phase 0 (t:=t) (by simpa using ht)
  norm_num only [Nat.cast_zero,Even.zero,ite_true,sub_zero] at h
  rw [w_initial] at h
  norm_num at h
  rw [h]
  rw [show -((1/50:ℝ)*t)= -t/50 by ring]
  ring

theorem first_residual {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) (b : Fin 2) :
    assembledResidual reference.data (reference.input t) (reference.state t) () b=
      if b=0 then (101/100)*Real.exp (-t/50) else Real.exp (-t/25) := by
  rw [reference_residual ht.1.le]
  change reference.input t b/100-(1/5)*w b t=_
  rw [reference_input_phase 0 (by simpa using ht)]
  norm_num only [Even.zero,ite_true]
  fin_cases b
  · change (101:ℝ)/100-(1/5)*w 0 t=(101/100)*Real.exp (-t/50)
    rw [first_value ⟨ht.1.le,ht.2.le⟩]
    norm_num
    ring
  · change (100:ℝ)/100-(1/5)*w 1 t=Real.exp (-t/25)
    rw [w_second ht.1.le]
    norm_num
    ring

theorem first_gain {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    actualGain reference t=1+Saturation.ratio
      ((101/100)*Real.exp (-t/50)+Real.exp (-t/25)) := by
  change 0+PageFamily.gain 1 (fun τ b ↦
    |assembledResidual reference.data (reference.input t) (reference.state t) τ b|)=_
  simp only [PageFamily.gain,zero_add,one_mul,first_residual ht]
  simp only [show (1:Fin 2)≠0 from by decide,ite_true,ite_false]
  rw [abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _)),abs_of_pos (Real.exp_pos _)]

/-- The gain changes along the solved trajectory inside one delivery phase. -/
theorem gain_moves : actualGain reference (1/50)<actualGain reference (1/100) := by
  rw [first_gain (by norm_num),first_gain (by norm_num)]
  suffices Saturation.ratio ((101/100)*Real.exp (-(1/50:ℝ)/50)+Real.exp (-(1/50:ℝ)/25))<
      Saturation.ratio ((101/100)*Real.exp (-(1/100:ℝ)/50)+Real.exp (-(1/100:ℝ)/25)) by linarith
  have ha : 0≤ (101/100)*Real.exp (-(1/50:ℝ)/50)+Real.exp (-(1/50:ℝ)/25) := by positivity
  have hb : 0≤ (101/100)*Real.exp (-(1/100:ℝ)/50)+Real.exp (-(1/100:ℝ)/25) := by positivity
  apply Saturation.ratio_strictMono ha hb
  have h0 : Real.exp (-(1/50:ℝ)/50)<Real.exp (-(1/100:ℝ)/50) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have h1 : Real.exp (-(1/50:ℝ)/25)<Real.exp (-(1/100:ℝ)/25) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

theorem initial_error (i : Fin 2) : 100≤ actualError reference i 0 := by
  change 100≤ reference.data.drive (reference.input 0 i) (reference.pulse 0 i)
    (mindValue (reference.state 0) i)-
      ∑ j,mindRelation (reference.state 0) i j*mindActivity (reference.state 0) j
  rw [reference_initial]
  simp only [initial,mindRelation,zero_mul,Finset.sum_const_zero,sub_zero]
  change 100≤ Source.drive 100 (1/2) (1/100) 1 _ _ _
  exact (reference_input_bounds 0 i).1.trans
    (Source.drive_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith [(reference_input_bounds 0 i).1]) (reference.pulse_mem 0 i) _).1

/-- Both II summands and every III component act at the actual entering
state. The displayed brackets exclude the positive common moving gain. -/
theorem initial_writers (i j : Fin 2) :
    0<(1-reference.data.β)*reference.data.presence (mindTrace (reference.state 0) j)*
      actualError reference i 0 ∧
    0<reference.data.β*mindActivity (reference.state 0) i*
      (reference.data.presence (mindTrace (reference.state 0) j)-
        mindRelation (reference.state 0) i j) := by
  rw [reference_presence (by norm_num),reference_initial]
  have hβ : reference.data.β=9999/10000 := (activity_eq 1).2.2.2
  rw [hβ]
  constructor
  · nlinarith [initial_error i]
  · fin_cases i <;> norm_num [initial,mindActivity,mindRelation]

theorem initial_values (i : Fin 2) (b : Fin 2) :
    0<assembledDrift reference.data (reference.input 0) (reference.pulse 0) (reference.state 0)
      (.inr (.inr (.inl (i,b,())))) := by
  rw [reference_value_drift (by norm_num),reference_residual (by norm_num),reference_initial,
    reference_eta]
  change 0<(1/10)*(if b=0 then (1:ℝ) else 2)*(reference.input 0 b/100-(1/5)*0)
  have h := (reference_input_bounds 0 b).1
  split_ifs <;> nlinarith

end
end MindFormal.A595Carried.Cycle
