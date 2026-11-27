import MindFormal.Run.A695LearningValue.FinitePathMap
import MindFormal.Run.A695LearningValue.NativeCompactPath
import MindFormal.Run.NativeScheduleMeasurability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory A695LearningValue
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- Actual finite native history times. Empty slots use the canonical
empty-history time zero; on an occupied slot this is its exact event time. -/
def FinitePathSystem.recordTime (F : FinitePathSystem N n T Λ J) (H : ℝ≥0)
    (w : CompactSources H J) (c : Bool) (k : ℕ) : ℝ :=
  ((F.finite H w).coupledHistory c).val.val k |>.1

theorem FinitePathSystem.history_measurable (F : FinitePathSystem N n T Λ J)
    (H : ℝ≥0) (c : Bool) :
    Measurable (fun w ↦ ((F.finite H w).coupledHistory c).val) := by
  let g := fun w ↦ (F.reads.guards c).comp (F.path H w)
  let v := fun w t ↦ F.reads.scores (Λ := Λ) c ((F.path H w).IccExtend H.property t)
  have hg : Measurable g :=
    (ContinuousMap.continuous_postcomp (F.reads.guards c)).measurable.comp (F.measurable H)
  have hv : Measurable (fun p : CompactSources H J × ℝ ↦ v p.1 p.2) :=
    (native_read_extend_continuous H.property (F.reads.scores c)).measurable.comp
      (((F.measurable H).comp measurable_fst).prodMk measurable_snd)
  let s (w : CompactSources H J) : NativeSchedule
      (fun t ↦ (g w).IccExtend H.property t) (v w) H (F.pause c) :=
    (F.finite H w).observe (F.path H w) c
  have hm := native_history_measurable_of_schedule H.property (F.pause_pos c) g v hg hv s
  convert hm using 1
  funext w
  exact (physical_coupled_solution (F.finite H w)).2 c

theorem FinitePathSystem.recordTime_measurable (F : FinitePathSystem N n T Λ J)
    (H : ℝ≥0) (c : Bool) (k : ℕ) : Measurable (fun w ↦ F.recordTime H w c k) := by
  exact measurable_fst.comp ((measurable_pi_apply k).comp
    (measurable_subtype_coe.comp (F.history_measurable H c)))

theorem FinitePathSystem.recordTime_bounds (F : FinitePathSystem N n T Λ J)
    (H : ℝ≥0) (w : CompactSources H J) (c : Bool) (k : ℕ) :
    0 ≤ F.recordTime H w c k ∧ F.recordTime H w c k ≤ H := by
  let s := (F.finite H w).observe (F.path H w) c
  have he := (physical_coupled_solution (F.finite H w)).2 c
  unfold recordTime
  rw [he]
  change 0 ≤ ((nativeActionHistory s).val k).1 ∧
    ((nativeActionHistory s).val k).1 ≤ H
  cases hn : (s.search k).event with
  | none => simp [nativeActionHistory,hn,emptyActionSlot]
  | some p =>
    have hlo := native_event_time_lower s k p.1 p.2 hn
    have hzero : 0 ≤ p.1 :=
      (mul_nonneg (Nat.cast_nonneg k) s.positive_pause.le).trans hlo
    have hhi := (s.search k).attained p.1 p.2 hn |>.2.1
    exact by simpa [nativeActionHistory,hn] using And.intro hzero hhi

/-- A bounded measurable full-state observation. It agrees with the
complete path whenever that path's compact supremum norm is at most five. -/
def FinitePathSystem.boundedState (F : FinitePathSystem N n T Λ J) (H : ℝ≥0)
    (w : CompactSources H J) :=
  let p := physicalPathValue (F.path H w)
  if ‖p‖ ≤ 5 then p else 0

theorem FinitePathSystem.boundedState_measurable (F : FinitePathSystem N n T Λ J)
    (H : ℝ≥0) : Measurable (F.boundedState H) := by
  have hp := (measurable_physicalPathValue (N := N) (n := n) (T := T) (Λ := Λ) H).comp
    (F.measurable H)
  exact hp.ite (measurableSet_le hp.norm measurable_const) measurable_const

theorem FinitePathSystem.boundedState_norm (F : FinitePathSystem N n T Λ J)
    (H : ℝ≥0) (w : CompactSources H J) : ‖F.boundedState H w‖ ≤ 5 := by
  unfold boundedState
  dsimp only
  split_ifs with h
  · exact h
  · simp

end
end MindFormal.A695LearningValue
