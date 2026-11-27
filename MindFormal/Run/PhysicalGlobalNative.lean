import MindFormal.Run.PhysicalGlobalFields
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: native observations of the actual global physical path. -/
def PhysicalGlobalData.native (G : PhysicalGlobalData N n T Λ) (H : ℝ) (c : Bool) :
    NativeSchedule (fun t ↦ G.reads.guards c (G.realPath t))
      (fun t ↦ G.reads.scores c (G.realPath t)) H (G.pause c) :=
  nativeScheduleOfPaths _ _ H (G.pause c) (G.pause_pos c)
    (fun i ↦ ((continuous_apply i).comp
      ((G.reads.guards c).continuous.comp G.realPath.continuous)).continuousOn)

/-- 02.12: global half-open focus pulse from the native records available
at the evaluation time. Agreement below makes the definition independent of
which larger finite horizon is used. -/
def PhysicalGlobalData.pulse (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) : ℝ :=
  nativeFocusPulse (G.native t true) t i

/-- 02.12, constant-additive native focus field: the global pulse equals
the native half-open pulse on every finite horizon at each t in [0,H]. All
hypotheses are primitive PhysicalGlobalData with actual continuous IV reads
and a positive focus pause. Finite native censoring proves this identity; no
pulse/horizon consistency is an input. -/
theorem physicalGlobal_native_focus_field (G : PhysicalGlobalData N n T Λ)
    (H t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) :
    G.pulse t i = nativeFocusPulse (G.native H true) t i := by
  exact native_pulse_horizon_compatible ht.2 le_rfl (G.native t true) (G.native H true) i

/-- 02.12, constant-additive real-path restriction: primitive global data
produce the same real-time state on [0,H] as the finite coupled path's Icc
extension. Outside that interval no agreement is asserted. -/
theorem physicalGlobal_realPath_eq (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    G.realPath t = (G.toFinite H).coupledPath.IccExtend H.property t := by
  have hn : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  calc
    G.realPath t = (G.toFinite H).coupledPath ⟨t, ht⟩ := by
      change G.path t.toNNReal = _
      simpa only [Real.coe_toNNReal t ht.1] using physicalGlobal_path_eq G H t.toNNReal hn
    _ = _ := (Set.IccExtend_val H.property (G.toFinite H).coupledPath ⟨t, ht⟩).symm

/-- 02.12, constant-additive native record identification: observing the
constructed global path on H gives exactly the event slots of the independently
assembled finite coupled run. Primitive global physical data suffice; guard/
score agreement is proved from global path restriction, including endpoint hits. -/
theorem physicalGlobal_native_event (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : Bool) (j : ℕ) :
    ((G.native H c).search j).event = G.finiteEvent H c j := by
  have he := native_schedule_local_censor (G.native H c)
    ((G.toFinite H).observe (G.toFinite H).coupledPath c) le_rfl
    (fun t ht ↦ congrArg (G.reads.guards c) (physicalGlobal_realPath_eq G H t ht))
    (fun t ht ↦ congrArg (G.reads.scores c) (physicalGlobal_realPath_eq G H t ht)) j
  change ((G.native H c).search j).event = censorNativeEvent H (G.finiteEvent H c j) at he
  rw [he]
  cases hf : G.finiteEvent H c j with
  | none => rfl
  | some p =>
    have hp := (((G.toFinite H).observe (G.toFinite H).coupledPath c).search j).attained
      p.1 p.2 hf |>.2.1
    simp [censorNativeEvent, hp]

/-- 02.12, constant-additive own-pulse identification: the global focus
pulse is exactly the half-open pulse of the finite run's OWN chronological
focus history on every horizon. This ties the new global native pulse to the
original reflected equation; it is not just a separately chosen native clock.
All assumptions are primitive PhysicalGlobalData. -/
theorem physicalGlobal_pulse_eq (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin N) :
    G.pulse t i = historyPulse (G.pause true) ((G.toFinite H).coupledHistory true).val t i := by
  rw [physicalGlobal_native_focus_field G H t ht i]
  have hr := (physical_coupled_solution (G.toFinite H)).2 true
  rw [hr]
  calc
    nativeFocusPulse (G.native H true) t i =
        nativeFocusPulse ((G.toFinite H).observe (G.toFinite H).coupledPath true) t i := by
      have he (j : ℕ) : ((G.native H true).search j).event =
          (((G.toFinite H).observe (G.toFinite H).coupledPath true).search j).event :=
        physicalGlobal_native_event G H true j
      unfold nativeFocusPulse
      congr 1
      apply propext
      apply exists_congr
      intro j
      apply exists_congr
      intro s
      rw [he j]
      rfl
    _ = _ := congrFun (congrFun (historyPulse_native
      ((G.toFinite H).observe (G.toFinite H).coupledPath true)).symm t) i

end
end MindFormal
