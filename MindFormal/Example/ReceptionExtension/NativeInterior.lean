import MindFormal.Example.ReceptionExtension.Prefix
import MindFormal.Example.ReceptionExtension.Interior
import MindFormal.Example.ReceptionExtension.ReferenceMargins

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- RV1.8's sharp full-state tube on the original reflected native run.
The exact calendar and floor inactivity are derived before Grönwall; first
exit removes the local coefficient restriction. -/
theorem native_tube (D : PhysicalGlobalData 2 2 Unit Unit)
    (extended : Bool) (ε h r e : ℝ) (hε : 0<ε) (hh : 0<h)
    (hr : 0<r) (hr24 : r<1/24) (he : 0≤e) (hsmall : h<r/(4*commonB))
    (hclose : e*Real.exp (2*commonL*h)<r/4)
    (hs : D.start=start) (hrd : D.reads=(mind (strength extended) ε h).reads)
    (hp : D.pause=fun _ ↦ 2*h) (hw : D.read=fun t hist ↦ returnedInput h t hist)
    (hdata : D.data=(mind (strength extended) ε h).drift)
    (hd : ∀ t : ℝ≥0, (t:ℝ)≤2*h → ‖D.driver t‖≤e) :
    let R := reference (strength extended) ε h (strength_nonnegative extended) hε hh
    ∀ t : HorizonTime (2*h), ‖D.state t-R.path t‖≤e*Real.exp (2*commonL*h) ∧
      ‖D.state t-R.path t‖<r/2 := by
  intro R
  let H : ℝ≥0 := ⟨2*h,(mul_pos (by norm_num) hh).le⟩
  let F := D.toFinite H
  let x := F.response F.coupledHistory
  let y := R.path
  let f := fun s ↦ assembledDrift (mind (strength extended) ε h).drift
    (calendar h s) firstFocus (x.IccExtend H.coe_nonneg s)
  let g := learningForcing (mind (strength extended) ε h).drift
    H.coe_nonneg R.input R.mode R.path
  let f0 := fun s ↦ assembledDrift F.data (F.coupledInput s) (F.coupledMode s)
    (x.IccExtend H.coe_nonneg s)
  have hxstate (t : HorizonTime (2*h)) : x t=D.state t := by
    have hh' := physicalGlobal_state_eq D H t t.property
    exact (Set.IccExtend_val H.coe_nonneg x t).symm.trans hh'.symm
  have hcal := native_calendar D (strength extended) ε h hh hs hrd hp hw
  have hf0 : IntervalIntegrable f0 volume 0 (2*h) :=
    (physical_response_spec F F.coupledHistory).2.2.choose
  have hff : EqOn f0 f (Ioo 0 (2*h)) := by
    intro s hst
    have hu : F.coupledInput s=D.input s :=
      (physicalGlobal_input_eq D H s ⟨hst.1.le,hst.2.le⟩).symm
    have hq : F.coupledMode s=D.pulse s :=
      (funext (physicalGlobal_pulse_eq D H s ⟨hst.1.le,hst.2.le⟩)).symm
    change assembledDrift D.data (F.coupledInput s) (F.coupledMode s) _=_
    rw [hu,hq,(hcal s hst).1,(hcal s hst).2,hdata]
  have hf : IntervalIntegrable f volume 0 (2*h) :=
    hf0.congr_uIoo (by
      rw [uIoo_of_le (show 0≤2*h from (mul_pos (by norm_num) hh).le)]
      exact hff)
  have hg : IntervalIntegrable g volume 0 (2*h) := R.integrable
  have hy (t : HorizonTime (2*h)) : y t=forcingInput H.coe_nonneg g hg start.val 0 t := by
    change R.path t=start.val+(∫ s in (0:ℝ)..(t:ℝ),g s)+0
    rw [add_zero]
    exact reference_integral R t
  have hyr (t : HorizonTime (2*h)) : ‖y t-start.val‖<r/2 :=
    (reference_half extended ε h r hε hh hr hr24 hsmall t).2
  have hxball (t : HorizonTime (2*h)) (ht : ‖x t-y t‖≤r/2) : ‖x t-start.val‖≤r := by
    have hb := norm_add_le (x t-y t) (y t-start.val)
    rw [sub_add_sub_cancel] at hb
    linarith [hyr t]
  have hprefix (T : HorizonTime (2*h)) (hT : ∀ t, t≤T → ‖x t-y t‖≤r/2) :
      ∀ t, t≤T → ‖x t-y t‖≤e*Real.exp (commonL*(t:ℝ)) := by
    have hfree := interior_free F F.coupledHistory T (fun t ht i ↦
      ball_activity_positive hr24 (hxball t (hT t ht)) i)
    have hx (t : HorizonTime (2*h)) (ht : t≤T) :
        x t=forcingInput H.coe_nonneg f hf start.val F.driver t := by
      rw [hfree t ht]
      change F.start.val+(∫ s in (0:ℝ)..(t:ℝ),f0 s)+F.driver t=
        start.val+(∫ s in (0:ℝ)..(t:ℝ),f s)+F.driver t
      rw [show F.start=start from hs]
      congr 2
      apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
      intro s hst
      exact hff ⟨hst.1,hst.2.trans_le t.property.2⟩
    apply ordinary_prefix H.coe_nonneg he commonL.coe_nonneg f g hf hg start.val
      F.driver x y T hx hy
      (fun t _ ↦ hd ⟨t,t.property.1⟩ t.property.2)
    intro t ht
    change ‖assembledDrift _ (calendar h t) firstFocus (x.IccExtend _ t)-
      assembledDrift _ (calendar h t) firstFocus (y.IccExtend _ t)‖≤_
    rw [show x.IccExtend H.coe_nonneg t=x t from Set.IccExtend_val H.coe_nonneg x t,
      show y.IccExtend H.coe_nonneg t=y t from Set.IccExtend_val H.coe_nonneg y t]
    exact complete_field_lipschitz extended ε h t hr24.le (x t) (y t)
      ((physical_response_spec F F.coupledHistory).2.1 t) (R.physical t)
      (hxball t (hT t ht)) (by linarith [hyr t])
  have htime (t : HorizonTime (2*h)) :
      e*Real.exp (commonL*(t:ℝ))≤e*Real.exp (2*commonL*h) := by
    apply mul_le_mul_of_nonneg_left _ he
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left t.property.2 commonL.coe_nonneg
    nlinarith
  have hz : ‖(x-y) ⟨0,le_rfl,H.coe_nonneg⟩‖<r/2 := by
    have hx0 : x ⟨0,le_rfl,H.coe_nonneg⟩=start.val :=
      (physical_response_spec F F.coupledHistory).1.trans (congrArg Subtype.val hs)
    have hy0 : y ⟨0,le_rfl,H.coe_nonneg⟩=start.val := learningReference_initial R
    change ‖x _-y _‖<r/2
    rw [hx0,hy0]
    simp only [sub_self,norm_zero]
    positivity
  have hclosed : ∀ t : HorizonTime (2*h), ‖x t-y t‖<r/2 := by
    by_contra hn
    push Not at hn
    obtain ⟨T,-,hex,hpre⟩ := continuousPath_first_exit H.coe_nonneg (x-y) hz hn
    have hb := (hprefix T hpre T le_rfl).trans (htime T)
    change ‖x T-y T‖=r/2 at hex
    rw [hex] at hb
    linarith
  intro t
  have hb := (hprefix t (fun s _ ↦ (hclosed s).le) t le_rfl).trans (htime t)
  rw [hxstate] at hb
  exact ⟨hb,by simpa only [hxstate] using hclosed t⟩

end
end MindFormal.ReceptionExtension
