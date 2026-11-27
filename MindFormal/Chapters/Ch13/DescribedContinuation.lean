import MindFormal.Run.PhysicalShift
import MindFormal.Run.FrozenReference
import MindFormal.Run.OwnConditionalExcursion
import MindFormal.Run.NativePrompt
import MindFormal.Tools.SequentialEvents
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- PI4.2, PI7.1, PI5b.12 and FF1.4 use the original physical equation
after its attained cut. The reduced reference pays its entire omitted
forcing in m; no writer or native input is reset. This pathwise step is
applied only after the own-driver excursion has been priced. -/
theorem continuation_error (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (c : HorizonTime (H : ℝ))
    (R : FrozenReference G.data ⟨(H : ℝ)-c,sub_nonneg.mpr c.property.2⟩)
    (d0 b L Δ room : ℝ) (hd0 : 0 ≤ d0) (hb : 0 ≤ b)
    (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖G.state c-R.start.val‖ ≤ d0)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 ((H : ℝ)-c))
    (hbudget : ∀ s : HorizonTime ((H : ℝ)-c), (∫ u in (0 : ℝ)..(s : ℝ),m u) ≤ Δ)
    (hnoise : ∀ u : HorizonTime ((H : ℝ)-c),
      (∀ v, v ≤ u → ‖G.state (c+v)-R.path v‖ ≤ room) →
      ∀ v, v ≤ u → ‖G.driver ((c : ℝ)+v).toNNReal-G.driver (c : ℝ).toNNReal‖ ≤ b)
    (hlocal : ∀ t : HorizonTime ((H : ℝ)-c),
      ‖G.state (c+t)-R.path t‖ ≤ room →
      ‖assembledDrift G.data (G.input (c+t)) (G.pulse (c+t)) (G.state (c+t))-
        frozenForcing G.data (sub_nonneg.mpr c.property.2) R.input R.mode R.path t‖ ≤
        L*‖G.state (c+t)-R.path t‖+m t)
    (hroom : 2*(d0+b+Δ)*Real.exp (2*L*((H : ℝ)-c)) < room) :
    ∀ t : HorizonTime ((H : ℝ)-c),
      ‖G.state (c+t)-R.path t‖ ≤ 2*(d0+b+Δ)*Real.exp (2*L*((H : ℝ)-c)) ∧
      ‖G.state (c+t)-R.path t‖ < room := by
  let D := G.toFinite H
  let x := D.response D.coupledHistory
  let y := shiftPath c x
  let w := shiftDriver c D.driver
  have hs (t : HorizonTime (H : ℝ)) : x t=G.state t := by
    exact ((physicalGlobal_state_eq G H t t.property).trans
      (Set.IccExtend_val H.coe_nonneg x t)).symm
  have hys (t : HorizonTime ((H : ℝ)-c)) : y t=G.state (c+t) := hs (shiftTime c t)
  have hw (t : HorizonTime (H : ℝ)) : D.driver t=G.driver (t : ℝ).toNNReal := by
    change G.driver ⟨t,t.property.1⟩=G.driver (t : ℝ).toNNReal
    congr 1
    exact Subtype.ext (Real.coe_toNNReal _ t.property.1).symm
  have hws (t : HorizonTime ((H : ℝ)-c)) :
      w t=G.driver ((c : ℝ)+t).toNNReal-G.driver (c : ℝ).toNNReal := by
    change D.driver (shiftTime c t)-D.driver c=_
    rw [hw,hw]
    rfl
  have hsol := (physical_response_spec D D.coupledHistory).shift c
  obtain ⟨hy0,_,hf,hy⟩ := hsol
  let f := fun t ↦ assembledDrift G.data (D.coupledInput (c+t)) (D.coupledMode (c+t))
    (y.IccExtend (sub_nonneg.mpr c.property.2) t)
  have hfg (t : HorizonTime ((H : ℝ)-c)) :
      f t=assembledDrift G.data (G.input (c+t)) (G.pulse (c+t)) (G.state (c+t)) := by
    have ht : (c : ℝ)+t ∈ Icc 0 (H : ℝ) :=
      ⟨add_nonneg c.property.1 t.property.1,by linarith [t.property.2]⟩
    dsimp only [f]
    rw [show y.IccExtend (sub_nonneg.mpr c.property.2) t=y t from
      Set.IccExtend_val _ y t,hys]
    have hu := physicalGlobal_input_eq G H (c+t) ht
    change G.input (c+t)=D.coupledInput (c+t) at hu
    have hq := funext (physicalGlobal_pulse_eq G H (c+t) ht)
    change G.pulse (c+t)=D.coupledMode (c+t) at hq
    rw [← hu,← hq]
  have hzero : ‖y ⟨0,le_rfl,sub_nonneg.mpr c.property.2⟩-
      R.path ⟨0,le_rfl,sub_nonneg.mpr c.property.2⟩‖ < room := by
    rw [hys]
    have hr0 := frozenReference_initial R
    change R.path ⟨0,le_rfl,sub_nonneg.mpr c.property.2⟩=R.start.val at hr0
    rw [hr0]
    simp only [add_zero]
    have hex := Real.one_le_exp (mul_nonneg (by positivity : 0 ≤ 2*L) (sub_nonneg.mpr c.property.2))
    have he := mul_le_mul_of_nonneg_left hex (show 0 ≤ 2*(d0+b+Δ) by positivity)
    exact hstart.trans_lt (by nlinarith)
  have herr := reflectedForcing_corridor_closed (sub_nonneg.mpr c.property.2)
    mindFloor f _ hf R.integrable (x c) R.start.val w 0 y R.path hy R.equation
    hd0 hb hL hΔ (by simpa only [hs] using hstart)
    (by
      intro u hu v hv
      rw [ContinuousMap.zero_apply,sub_zero,hws]
      apply hnoise u _ v hv
      intro r hr
      convert hu r hr using 1
      rw [hys]
      rfl)
    m hm hbudget
    (by
      intro t ht
      rw [hfg,hys]
      apply hlocal t
      convert ht using 1
      rw [hys]
      rfl) hzero hroom
  intro t
  convert herr t using 1 <;> rw [hys] <;> rfl

end
end MindFormal.DescribedChoice
