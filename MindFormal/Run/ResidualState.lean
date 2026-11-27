import MindFormal.Run.ResidualGroupMeasurability
import MindFormal.Run.GroupReplayClocks
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- The only retained group coordinates. `Memory` denotes the world's
declared current memory, not a replay record or a clock. -/
abbrev CurrentGroupState (A : Type*) (N n : A → ℕ) (T Λ : A → Type*) (Memory : Type*) :=
  ((a : A) → CurrentMindState (N a) (n a) (T a) (Λ a)) × Memory

namespace RetainedClock

/-- End-of-segment refractory duration, including an entering release
which has not yet expired. On native histories every new release exceeds
the entering release; taking the maximum also defines the ambient map. -/
def remainingRelease {N : ℕ} (H pause : ℝ) (enter : ℝ≥0)
    (h : FiniteActionHistory (Fin N)) : ℝ≥0 :=
  (max (enter : ℝ) (release pause h) - H).toNNReal

theorem remainingRelease_measurable {N : ℕ} (H pause : ℝ) :
    Measurable (fun p : ℝ≥0 × FiniteActionHistory (Fin N) ↦
      remainingRelease H pause p.1 p.2) := by
  exact (measurable_coe_nnreal_real.comp measurable_fst |>.max
    ((release_measurable pause).comp measurable_snd) |>.sub_const H).real_toNNReal

/-- Only the last future focus can still be live at the endpoint, because
native focus times are separated by a full pause. The old pulse is carried
separately. This is a duration decoder, not a sufficiency assertion. -/
def remainingPulse {N : ℕ} (H pause : ℝ) (enter : Fin N → ℝ≥0)
    (h : FiniteActionHistory (Fin N)) (i : Fin N) : ℝ≥0 :=
  max ((enter i : ℝ) - H).toNNReal
    (if nextIndex h ≠ 0 ∧ (h.val (nextIndex h - 1)).2 = Sum.inl i
      then ((h.val (nextIndex h - 1)).1 + pause - H).toNNReal else 0)

theorem remainingPulse_measurable {N : ℕ} (H pause : ℝ) :
    Measurable (fun p : (Fin N → ℝ≥0) × FiniteActionHistory (Fin N) ↦
      remainingPulse H pause p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  have hi : Measurable (fun p : (Fin N → ℝ≥0) × FiniteActionHistory (Fin N) ↦
      nextIndex p.2) := nextIndex_measurable.comp measurable_snd
  have hs : Measurable (fun p : (Fin N → ℝ≥0) × FiniteActionHistory (Fin N) ↦
      p.2.val (nextIndex p.2 - 1)) :=
    history_slot_measurable.comp (measurable_snd.prodMk (hi.sub measurable_const))
  have hl : MeasurableSet {p : (Fin N → ℝ≥0) × FiniteActionHistory (Fin N) |
      (p.2.val (nextIndex p.2 - 1)).2 = Sum.inl i} := by
    convert hs.snd ((measurableSet_singleton i).inl_image (β := Unit)) using 1
    ext p
    simp
  exact ((measurable_coe_nnreal_real.comp
    ((measurable_pi_apply i).comp measurable_fst)).sub_const H).real_toNNReal.max
      (((hs.fst.add_const pause).sub_const H).real_toNNReal.ite
        ((measurableSet_eq_fun hi measurable_const).compl.inter hl) measurable_const)

/-- The decoder is measurable also when the cut is a random encounter. -/
theorem remainingPulse_joint_measurable {N : ℕ} (pause : ℝ) :
    Measurable (fun p : (ℝ × (Fin N → ℝ≥0)) × FiniteActionHistory (Fin N) ↦
      remainingPulse p.1.1 pause p.1.2 p.2) := by
  apply Measurable.of_eval
  intro i
  have hi : Measurable (fun p : (ℝ × (Fin N → ℝ≥0)) × FiniteActionHistory (Fin N) ↦
      nextIndex p.2) := nextIndex_measurable.comp measurable_snd
  have hs : Measurable (fun p : (ℝ × (Fin N → ℝ≥0)) × FiniteActionHistory (Fin N) ↦
      p.2.val (nextIndex p.2 - 1)) :=
    history_slot_measurable.comp (measurable_snd.prodMk (hi.sub measurable_const))
  have hl : MeasurableSet {p : (ℝ × (Fin N → ℝ≥0)) × FiniteActionHistory (Fin N) |
      (p.2.val (nextIndex p.2 - 1)).2 = Sum.inl i} := by
    convert hs.snd ((measurableSet_singleton i).inl_image (β := Unit)) using 1
    ext p
    simp
  exact ((measurable_coe_nnreal_real.comp
    ((measurable_pi_apply i).comp measurable_fst.snd)).sub measurable_fst.fst).real_toNNReal.max
      (((hs.fst.add_const pause).sub measurable_fst.fst).real_toNNReal.ite
        ((measurableSet_eq_fun hi measurable_const).compl.inter hl) measurable_const)

/-- Remaining release is jointly measurable also in the cut time. -/
theorem remainingRelease_joint_measurable {N : ℕ} (pause : ℝ) :
    Measurable (fun p : (ℝ × ℝ≥0) × FiniteActionHistory (Fin N) ↦
      remainingRelease p.1.1 pause p.1.2 p.2) := by
  exact ((measurable_coe_nnreal_real.comp measurable_fst.snd).max
    ((release_measurable pause).comp measurable_snd) |>.sub measurable_fst.fst).real_toNNReal

end RetainedClock

end
end MindFormal
