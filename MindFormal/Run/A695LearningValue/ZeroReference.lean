import MindFormal.Run.ResponsivePerturbation.Reference
import MindFormal.Run.ActualWriting

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Every coordinate of the zero-driver native reference satisfies its
ordinary integral equation. Nonnegative targets make the activity floor
inactive; this is derived from the reflected equation. -/
theorem zeroReference_coordinate (G : PhysicalGlobalData N n T Λ) (hG : G.driver = 0)
    {t : ℝ} (ht : 0 ≤ t) (c : CoordinateIndex (Fin N) n T Λ) :
    G.state t c=G.start.val c+
      ∫ s in (0:ℝ)..t,assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c := by
  let H : ℝ≥0 := ⟨t,ht⟩
  let R := ResponsivePerturbation.reference G hG H
  let tt : HorizonTime (H:ℝ) := ⟨t,ht,le_rfl⟩
  have hh := congrArg (fun f : C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ) ↦ f tt c)
    (learningReference_floor_inactive R)
  have hp := ResponsivePerturbation.reference_state G hG H t ⟨ht,le_rfl⟩
  have hi : IntervalIntegrable (learningForcing G.data H.coe_nonneg R.input R.mode R.path)
      volume 0 t := R.integrable
  let L : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have hc := L.intervalIntegral_comp_comm hi
  change (∫ s in (0:ℝ)..t,learningForcing G.data H.coe_nonneg R.input R.mode R.path s c)=
    (∫ s in (0:ℝ)..t,learningForcing G.data H.coe_nonneg R.input R.mode R.path s) c at hc
  have he : (∫ s in (0:ℝ)..t,learningForcing G.data H.coe_nonneg R.input R.mode R.path s c)=
      ∫ s in (0:ℝ)..t,assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    unfold learningForcing
    dsimp only [R]
    rw [ResponsivePerturbation.reference_state G hG H s hs,
      (ResponsivePerturbation.reference_input_mode G hG H s hs).1,
      (ResponsivePerturbation.reference_input_mode G hG H s hs).2]
  change R.path tt c=R.free tt c at hh
  have hx : R.path tt c=G.state t c := by
    have hh' := congrArg (fun f : MindState (Fin N) n T Λ ↦ f c)
      (Set.IccExtend_val H.coe_nonneg R.path tt)
    exact hh'.symm.trans (congrFun hp c)
  rw [hx] at hh
  simp only [LearningReference.free,forcingInput,horizonPrimitive,ContinuousMap.add_apply,
    ContinuousMap.const_apply,ContinuousMap.coe_mk,Pi.add_apply,add_zero] at hh
  change G.state t c=G.start.val c+
    (∫ s in (0:ℝ)..t,learningForcing G.data H.coe_nonneg R.input R.mode R.path s) c at hh
  rw [← hc,he] at hh
  exact hh

theorem zeroReference_increment (G : PhysicalGlobalData N n T Λ) (hG : G.driver = 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (c : CoordinateIndex (Fin N) n T Λ) :
    G.state t c-G.state s c=
      ∫ z in s..t,assembledDrift G.data (G.input z) (G.pulse z) (G.state z) c := by
  have h0 := zeroReference_coordinate G hG hs c
  have h1 := zeroReference_coordinate G hG (hs.trans hst) c
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (physicalGlobal_drift_coordinate_integrable G c le_rfl hs)
    (physicalGlobal_drift_coordinate_integrable G c hs hst)
  linarith

end
end MindFormal.A695LearningValue
