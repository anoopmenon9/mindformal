import MindFormal.Tools.ScalarOU
import MindFormal.Run.CoupledEquations
import MindFormal.Run.PhysicalCoupledUniqueness
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.20 / SE1, B5 / SE1--SE3. At H,rate>=0, let a nonnegative continuous path solve
the scalar reflected equation with an integrable time-dependent target and
continuous driver. If lo<=target(s)<=hi through T, the constructed reflected
OU paths with those constant targets, the SAME driver and the actual initial
state enclose it at T. No ordering, smooth target or conditioning is input. -/
theorem scalar_target_enclosure {H lo hi : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (target : ℝ → ℝ)
    (hx : ScalarDynamics hH x w (fun t ↦ ν * (target t - x.IccExtend hH t)))
    (T : HorizonTime H) (hb : ∀ s : HorizonTime H, s ≤ T → lo ≤ target s ∧ target s ≤ hi) :
    scalarOU hH ν lo (x ⟨0,le_rfl,hH⟩) w T ≤ x T ∧
      x T ≤ scalarOU hH ν hi (x ⟨0,le_rfl,hH⟩) w T := by
  have hs := hx.nonnegative ⟨0,le_rfl,hH⟩
  constructor
  · apply scalar_same_innovation_order hH _ x w _ _
      (scalarOU_dynamics hH ν lo hs w) hx T
      (by rw [scalarOU_initial hH ν lo hs w])
    intro s hst hxs
    change (ν : ℝ)*(lo-Set.IccExtend hH (scalarOU hH ν lo (x ⟨0,le_rfl,hH⟩) w) s) ≤
      ν*(target s-Set.IccExtend hH x s)
    rw [Set.IccExtend_val,Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hb s hst).1 hxs) ν.coe_nonneg
  · apply scalar_same_innovation_order hH x _ w _ _ hx
      (scalarOU_dynamics hH ν hi hs w) T
      (by rw [scalarOU_initial hH ν hi hs w])
    intro s hst hxs
    change (ν : ℝ)*(target s-Set.IccExtend hH x s) ≤
      ν*(hi-Set.IccExtend hH (scalarOU hH ν hi (x ⟨0,le_rfl,hH⟩) w) s)
    rw [Set.IccExtend_val,Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hb s hst).2 hxs) ν.coe_nonneg

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 / SE1, B5: the full target read on a finite constructed physical response,
including its world input, native focus history, signed learned coordinates,
all pool contributors and traces. -/
def PhysicalCouplingData.scalarTarget (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) (s : ℝ) : ℝ :=
  normalizedTarget D.data.activity.σ D.data.activity.g
    (assembledInputs D.data (D.world.input (h false).val s)
      (historyPulse (D.pause true) (h true).val s)
      ((D.response h).IccExtend D.horizon_nonneg s)) i

/-- 02.20 / SE1, B5, constant amplitudes. Every activity coordinate of the fully
constructed finite coupled response satisfies ScalarDynamics with its full
actual target and its own original innovation. PhysicalCouplingData, valid
histories and the coordinate are the only inputs. Integrability, positivity,
initial value and regulator minimality all come from the constructed run. -/
theorem physical_scalar_dynamics (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) :
    ScalarDynamics D.horizon_nonneg (pathCoordinate (D.response h) (.inr (.inl i)))
      (pathCoordinate D.driver (.inr (.inl i)))
      (fun s ↦ D.data.activity.ν * (D.scalarTarget h i s -
        (pathCoordinate (D.response h) (.inr (.inl i))).IccExtend D.horizon_nonneg s)) := by
  let f := fun s ↦ assembledDrift D.data (D.world.input (h false).val s)
    (historyPulse (D.pause true) (h true).val s)
    ((D.response h).IccExtend D.horizon_nonneg s)
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr (.inl i))
  have hi : IntervalIntegrable (fun s ↦ f s (.inr (.inl i))) volume 0 H := by
    have hfull := (physical_response_spec D h).2.2.choose
    exact ⟨proj.integrable_comp hfull.1,proj.integrable_comp hfull.2⟩
  obtain ⟨hk0,hkc,hkm,hkf⟩ := physical_regulator_properties D h i
  refine ⟨hi,⟨⟨fun t ↦ D.regulator h t i,hkc⟩,hk0,hkm,hkf,?_⟩,?_⟩
  · intro t
    have he := physical_response_activity D h t i
    have hzero := (physical_response_spec D h).1
    change mindActivity (D.response h t) i =
      mindActivity (D.response h ⟨0,le_rfl,D.horizon_nonneg⟩) i + _ +
      (mindActivity (D.driver t) i - mindActivity (D.driver ⟨0,le_rfl,D.horizon_nonneg⟩) i) + _
    rw [hzero,D.driver_zero]
    simpa only [mindActivity,Pi.zero_apply,sub_zero] using! he
  · intro t
    exact (physical_response_spec D h).2.1 t |>.1 i

/-- 02.20 / SE1, B5 for the actual finite run. Primitive constant-amplitude coupling
data and a target enclosure along its OWN coupled history through a horizon
time suffice for ordering by the two constructed scalar OU processes. Their
initial activity and innovation are exactly those of the actual run. -/
theorem physical_scalar_comparison (D : PhysicalCouplingData H N n T Λ)
    (i : Fin N) {lo hi : ℝ} (t : HorizonTime H)
    (hb : ∀ s : HorizonTime H, s ≤ t →
      lo ≤ D.scalarTarget D.coupledHistory i s ∧ D.scalarTarget D.coupledHistory i s ≤ hi) :
    let ν : ℝ≥0 := ⟨D.data.activity.ν,D.data.activity.ν_pos.le⟩
    let w := pathCoordinate D.driver (.inr (.inl i))
    scalarOU D.horizon_nonneg ν lo (mindActivity D.start.val i) w t ≤
      mindActivity (D.response D.coupledHistory t) i ∧
    mindActivity (D.response D.coupledHistory t) i ≤
      scalarOU D.horizon_nonneg ν hi (mindActivity D.start.val i) w t := by
  have hh := scalar_target_enclosure D.horizon_nonneg
    ⟨D.data.activity.ν,D.data.activity.ν_pos.le⟩ _ _ (D.scalarTarget D.coupledHistory i)
    (physical_scalar_dynamics D D.coupledHistory i) t hb
  simpa only [pathCoordinate,ContinuousMap.coe_mk,(physical_response_spec D D.coupledHistory).1,
    mindActivity] using hh

end
end MindFormal
