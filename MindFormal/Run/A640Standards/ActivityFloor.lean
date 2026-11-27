import MindFormal.Run.OwnBox
import MindFormal.Run.ReflectedLikelihoodPath.Activity
import MindFormal.Tools.A640Standards.NoiseFloor

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory CalibrationTransfer ReflectedOU
open scoped NNReal

namespace NativeFloor
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def activityPath (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i : Fin N) :
    C(HorizonTime (H : ℝ),ℝ) :=
  ⟨fun t ↦ G.x t i,(continuous_apply (.inr (.inl i))).comp
    (G.state.continuous.comp continuous_subtype_val)⟩

def driverPath (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i : Fin N) :
    C(HorizonTime (H : ℝ),ℝ) :=
  ⟨fun t ↦ G.driver (Real.toNNReal t) (.inr (.inl i)),by fun_prop⟩

def pushPath (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i : Fin N) :
    C(HorizonTime (H : ℝ),ℝ) :=
  ⟨fun t ↦ G.realPush t i,by fun_prop⟩

/-- The scalar normal equation is derived from the constructed full
native path. Only the actual activity floor appears. -/
def ordinary (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i : Fin N) :
    NormalDynamics H.coe_nonneg (some 0) none (activityPath G H i) (driverPath G H i)
      (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inl i))) where
  lower := pushPath G H i
  upper := 0
  lower_mono := by
    intro s t hst
    exact (physicalGlobal_push_properties G i).2.1 (Real.toNNReal_le_toNNReal hst)
  upper_mono := monotone_const
  lower_bound := by
    intro a ha t
    cases Option.some.inj ha
    exact (G.realPath t).property.1 i
  upper_bound := by intro b hb; cases hb
  lower_absent := by intro h; cases h
  upper_absent := fun _ ↦ rfl
  lower_flat := by
    intro a ha s t hst hp
    cases Option.some.inj ha
    exact (physicalGlobal_reflection_field G i).2.2.2 s t s.property.1 hst
      (fun u hu ↦ hp ⟨u,s.property.1.trans hu.1,hu.2.trans t.property.2⟩ hu)
  upper_flat := by intro b hb; cases hb
  integrable := physicalGlobal_drift_coordinate_integrable G _ le_rfl H.coe_nonneg
  equation := by
    intro t
    have he := physicalGlobal_coordinate_equation G t t.property.1 (.inr (.inl i))
    simpa only [activityPath,driverPath,pushPath,ContinuousMap.coe_mk,
      ContinuousMap.zero_apply,sub_zero,Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,
      PhysicalGlobalData.x,mindActivity] using he

theorem lower_process (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i : Fin N)
    (t : HorizonTime (H : ℝ)) :
    scalarOU H.coe_nonneg ⟨G.data.activity.ν,G.data.activity.ν_pos.le⟩ 0 0
      (driverPath G H i) t ≤ activityPath G H i t := by
  let ν : ℝ≥0 := ⟨G.data.activity.ν,G.data.activity.ν_pos.le⟩
  let w := driverPath G H i
  let x := activityPath G H i
  have hx := ordinary G H i
  have hz := scalarOU_dynamics H.coe_nonneg ν 0 (le_rfl : (0:ℝ) ≤ 0) w
  have hc := scalar_dissipative_upper_comparison H.coe_nonneg
    (scalarOU H.coe_nonneg ν 0 0 w) x w w _ _ hz hx.integrable
    (hx.lower_bound 0 rfl) ⟨hx.lower,hx.lower_mono,by
      intro s
      simpa only [hx.upper_absent rfl,ContinuousMap.zero_apply,sub_zero] using hx.equation s⟩
    t (le_rfl : (0:ℝ) ≤ 0)
    (by rw [scalarOU_initial H.coe_nonneg ν 0 le_rfl w];
        linarith [hx.lower_bound 0 rfl ⟨0,le_rfl,H.coe_nonneg⟩])
    (by intro s _; simp)
    (by
      intro s _ hs
      simp only [ContinuousMap.coe_IccExtend,Set.IccExtend_val]
      change G.data.activity.ν * (0 - scalarOU H.coe_nonneg ν 0 0 w s) ≤
        G.data.activity.ν * (G.target i s - G.x s i)
      have hT : 0 ≤ G.target i (s:ℝ) := le_max_right _ _
      change G.x s i ≤ scalarOU H.coe_nonneg ν 0 0 w s at hs
      nlinarith [G.data.activity.ν_pos])
  linarith

end NativeFloor
end
end MindFormal.A640Standards
