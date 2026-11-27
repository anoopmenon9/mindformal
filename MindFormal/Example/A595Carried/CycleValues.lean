import MindFormal.Example.A595Carried.CycleBox
import MindFormal.Example.A595Carried.CycleReturn
import MindFormal.Tools.A595Carried.LinearStep
import MindFormal.Tools.A595Carried.TwoPhase

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reference_presence {t : ℝ} (ht : 0≤ t) (i : Fin 2) :
    reference.data.presence (mindTrace (reference.state t) i)=1/10 := by
  change cap (mindTrace (reference.state t) i ())=1/10
  exact ValueWitnesses.NeutralFocus.cap_plateau (by linarith [(reference_box t ht).2.2 i])

theorem reference_presence_gradient {t : ℝ} (ht : 0≤ t) (i : Fin 2) (l : Unit) :
    reference.data.presenceDerivative (mindTrace (reference.state t) i) l=0 := by
  change canonicalPresenceGradient presence (mindTrace (reference.state t) i) l=0
  unfold canonicalPresenceGradient
  have hr : 0≤ mindTrace (reference.state t) i := fun l ↦
    (reference.realPath t).property.2 i l
  rw [ValueWitnesses.NeutralFocus.presence_fderiv (mindTrace (reference.state t) i) hr]
  have hs : ValueWitnesses.NeutralFocus.capSlope (mindTrace (reference.state t) i ())=0 := by
    unfold ValueWitnesses.NeutralFocus.capSlope
    rw [max_eq_right (by linarith [(reference_box t ht).2.2 i])]
  simp only [hs,zero_smul,zero_apply]

theorem reference_response (v : Fin 2 → ℝ) (b : Fin 2) : reference.data.response v b=v b := by
  change (∑ c,(data.response b c:ℝ)*v c)=v b
  fin_cases b <;> norm_num [data,Fin.sum_univ_two]

theorem reference_eta (b : Fin 2) : reference.data.η b=if b=0 then 1 else 2 := by
  change (data.η b:ℝ)=if b=0 then 1 else 2
  fin_cases b <;> norm_num [data]

theorem reference_tau : reference.data.τ ()=1 := by
  change ((1:ℚ):ℝ)=1
  norm_num

theorem reference_value_drift {t : ℝ} (ht : 0≤ t) (i : Fin 2) (b : Fin 2) :
    assembledDrift reference.data (reference.input t) (reference.pulse t) (reference.state t)
      (.inr (.inr (.inl (i,b,())))) =
      (1/10)*reference.data.η b*assembledResidual reference.data (reference.input t)
        (reference.state t) () b := by
  change reference.data.presence _*reference.data.η b*reference.data.response _ b=_
  rw [reference_presence ht,reference_response]

/-- Equality across contributors is derived from full III, its equal
plateau presences and equal entering values. No residual term is dropped. -/
theorem reference_values_equal {t : ℝ} (ht : 0≤ t) (i : Fin 2) (b : Fin 2) :
    mindValue (reference.state t) i b ()=mindValue (reference.state t) 0 b () := by
  have hi := physicalGlobal_increment reference (.inr (.inr (.inl (i,b,())))) rfl le_rfl ht
  have h0 := physicalGlobal_increment reference (.inr (.inr (.inl (0,b,())))) rfl le_rfl ht
  have he : (∫ s in (0:ℝ)..t,assembledDrift reference.data (reference.input s)
      (reference.pulse s) (reference.state s) (.inr (.inr (.inl (i,b,())))))=
      ∫ s in (0:ℝ)..t,assembledDrift reference.data (reference.input s)
        (reference.pulse s) (reference.state s) (.inr (.inr (.inl (0,b,())))) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    dsimp only
    rw [reference_value_drift hs.1.le,reference_value_drift hs.1.le]
  have hd (s : ℝ) (j : Fin 2) : reference.driver s.toNNReal
      (.inr (.inr (.inl (j,b,()))))=0 := rfl
  rw [hd,hd,sub_self,add_zero,reference_initial] at hi h0
  change mindValue (reference.state t) i b ()-0=_ at hi
  change mindValue (reference.state t) 0 b ()-0=_ at h0
  linarith

theorem reference_residual {t : ℝ} (ht : 0≤ t) (b : Fin 2) :
    assembledResidual reference.data (reference.input t) (reference.state t) () b=
      reference.input t b/100-(1/5)*mindValue (reference.state t) 0 b () := by
  have hp (i : Fin 2) : assembledPresenceRate reference.data (reference.state t) i=0 := by
    unfold assembledPresenceRate
    simp only [reference_presence_gradient ht,zero_mul,Finset.sum_const_zero]
  have hr : reference.data.reward (reference.input t) b=reference.input t b/100 := by
    exact delivery_eq 1 (reference.input t) b
  unfold assembledResidual
  rw [hr]
  simp only [hp,reference_presence ht,reference_tau,div_one,zero_sub,Fin.sum_univ_two,
    reference_values_equal ht]
  ring

end
end MindFormal.A595Carried.Cycle
