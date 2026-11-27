import MindFormal.Run.A617Judgment.Certificate
import MindFormal.Tools.A617Judgment.Reflected
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory CountableContinuationRepair CountableScopeRepair ReflectedOU
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def activityState (G : SharpPath N n T Λ) (i : Fin N) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ mindActivity (G.state t) i, by unfold mindActivity; fun_prop⟩

def activityPrimitive (G : SharpPath N n T Λ) (i : Fin N) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), G.data.activity.ν *
      (G.target i s - mindActivity (G.state s) i), by
    have hi := ((G.target_integrable i H.coe_nonneg).sub
      (((continuous_apply (.inr (.inl i))).comp G.state.continuous).intervalIntegrable
        (0 : ℝ) (H : ℝ))).const_mul G.data.activity.ν
    have hc := (hi.absolutelyContinuousOnInterval_intervalIntegral
      (show (0 : ℝ) ∈ uIcc 0 (H : ℝ) by simp)).continuousOn
    rw [uIcc_of_le H.coe_nonneg] at hc
    exact hc.domRestrict⟩

/-- A continuous representative of the actual original activity innovation;
the next theorem proves equality, rather than changing the driving noise. -/
def activityDriver (G : SharpPath N n T Λ) (i : Fin N) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ mindActivity (G.state t) i - mindActivity (G.state 0) i -
      activityPrimitive G i H t - G.realPush t i, by unfold mindActivity; fun_prop⟩

theorem activityDriver_eq (G : SharpPath N n T Λ) (i : Fin N) (H : ℝ≥0)
    (t : HorizonTime (H : ℝ)) :
    activityDriver G i H t = G.driver (t : ℝ).toNNReal (.inr (.inl i)) := by
  have hh := G.activity_increment i (a := 0) (b := (t : ℝ)) le_rfl t.property.1
  rw [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, (G.reflection_field i).1] at hh
  change mindActivity (G.state t) i - mindActivity (G.state 0) i -
    (∫ s in (0 : ℝ)..(t : ℝ), G.data.activity.ν *
      (G.target i s - mindActivity (G.state s) i)) - G.realPush t i = _
  linarith

theorem activity_scalar (G : SharpPath N n T Λ) (i : Fin N) (H : ℝ≥0) :
    ScalarDynamics H.coe_nonneg (activityState G i H) (activityDriver G i H)
      (fun s ↦ G.data.activity.ν * (G.target i s -
        (activityState G i H).IccExtend H.coe_nonneg s)) := by
  let x := activityState G i H
  let w := activityDriver G i H
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) H) :
      x.IccExtend H.coe_nonneg s = mindActivity (G.state s) i := by
    exact Set.IccExtend_val H.coe_nonneg x ⟨s, hs⟩
  have hi := ((G.target_integrable i H.coe_nonneg).sub
    ((x.IccExtend H.coe_nonneg).continuous.intervalIntegrable _ _)).const_mul G.data.activity.ν
  let k : C(HorizonTime (H : ℝ), ℝ) := ⟨fun t ↦ G.realPush t i, by fun_prop⟩
  refine ⟨hi, ⟨k, (G.reflection_field i).1, ?_, ?_, ?_⟩,
    fun t ↦ (G.physical t).1 i⟩
  · intro a b hab
    exact (G.reflection_field i).2.2.1 a.property.1 b.property.1 hab
  · intro a b hab hp
    apply (G.reflection_field i).2.2.2 a b a.property.1 hab
    intro s hs
    exact hp ⟨s, a.property.1.trans hs.1, hs.2.trans b.property.2⟩ hs
  · intro t
    have hh := G.activity_increment i (a := 0) (b := (t : ℝ)) le_rfl t.property.1
    have he : (∫ s in (0 : ℝ)..(t : ℝ), G.data.activity.ν *
        (G.target i s - x.IccExtend H.coe_nonneg s)) =
        (∫ s in (0 : ℝ)..(t : ℝ), G.data.activity.ν *
          (G.target i s - mindActivity (G.state s) i)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      dsimp only
      rw [heq s ⟨hs.1, hs.2.trans t.property.2⟩]
    change mindActivity (G.state t) i = mindActivity (G.state 0) i + _ +
      (w t - w ⟨0, le_rfl, H.coe_nonneg⟩) + G.realPush t i
    rw [he, activityDriver_eq, activityDriver_eq,
      Real.toNNReal_zero, G.driver_zero, Pi.zero_apply] at *
    rw [(G.reflection_field i).1] at hh
    linarith

def nativeActivityLift (G : SharpPath N n T Λ) (i : Fin N) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), ℝ) :=
  weightedTarget H.coe_nonneg G.data.activity.ν (mindActivity (G.state 0) i)
    (G.target i) (G.target_integrable i H.coe_nonneg) +
      lift H.coe_nonneg G.data.activity.ν (activityDriver G i H)

theorem nativeActivityLift_eq (G : SharpPath N n T Λ) (i : Fin N) (H : ℝ≥0)
    (t : HorizonTime (H : ℝ)) :
    nativeActivityLift G i H t = mindActivity (G.state 0) i +
      G.data.activity.ν * (∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (G.data.activity.ν*s) * G.target i s) +
      lift H.coe_nonneg G.data.activity.ν (activityDriver G i H) t := by
  change weightedTarget _ _ _ _ _ t + _ = _
  rw [weightedTarget_eq]

theorem native_activity_formula (G : SharpPath N n T Λ) (i : Fin N) (H : ℝ≥0)
    (t : HorizonTime (H : ℝ)) :
    mindActivity (G.state t) i = Real.exp (-G.data.activity.ν*t) *
      (nativeActivityLift G i H t + floorRegulator (nativeActivityLift G i H) t) := by
  have hw : activityDriver G i H ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    rw [activityDriver_eq, Real.toNNReal_zero, G.driver_zero, Pi.zero_apply]
  exact reflected_target_formula H.coe_nonneg
    ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩
    (activityState G i H) (activityDriver G i H) (G.target i)
    (G.target_integrable i H.coe_nonneg) hw (activity_scalar G i H) t

end
end MindFormal.A617Judgment
