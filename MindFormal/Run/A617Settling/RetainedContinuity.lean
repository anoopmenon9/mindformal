import MindFormal.Run.ResidualState
import MindFormal.Run.A617Settling.TimedLimits
set_option linter.style.header false

/-! Continuity of the sufficient release and unfinished-pulse decoders
under stable finite marks and converging event times. -/
namespace MindFormal.A617Settling
noncomputable section
open Set Filter Topology RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem retained_release_converge (h : ℕ → FiniteActionHistory (Fin 1))
    (z : FiniteActionHistory (Fin 1))
    (hl : ∀ᶠ n in atTop, ∀ j, ((h n).val j).2 = (z.val j).2)
    (ht : ∀ j, Tendsto (fun n ↦ ((h n).val j).1) atTop (𝓝 (z.val j).1)) (p : ℝ) :
    Tendsto (fun n ↦ release p (h n)) atTop (𝓝 (release p z)) := by
  have hn : ∀ᶠ n in atTop, nextIndex (h n) = nextIndex z :=
    hl.mono (fun n hn ↦ nextIndex_eq_of_labels (h n) z hn)
  by_cases hz : nextIndex z = 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [hn] with n hn
    simp [release, hn, hz]
  · have hf := (ht (nextIndex z-1)).add_const p
    rw [show release p z = (z.val (nextIndex z-1)).1+p by simp [release, hz]]
    apply hf.congr'
    filter_upwards [hn] with n hn
    simp only [release,hn,ite_eq_right hz]

theorem retained_remainder_converge (h : ℕ → FiniteActionHistory (Fin 1))
    (z : FiniteActionHistory (Fin 1))
    (hl : ∀ᶠ n in atTop, ∀ j, ((h n).val j).2 = (z.val j).2)
    (ht : ∀ j, Tendsto (fun n ↦ ((h n).val j).1) atTop (𝓝 (z.val j).1))
    (enter : ℕ → ℝ≥0) (v : ℝ≥0) (he : Tendsto enter atTop (𝓝 v)) (T p : ℝ) :
    Tendsto (fun n ↦ remainingRelease T p (enter n) (h n)) atTop
      (𝓝 (remainingRelease T p v z)) :=
  tendsto_real_toNNReal (((continuous_subtype_val.tendsto v |>.comp he).max
    (retained_release_converge h z hl ht p)).sub_const T)

theorem retained_pulse_converge (h : ℕ → FiniteActionHistory (Fin 1))
    (z : FiniteActionHistory (Fin 1))
    (hl : ∀ᶠ n in atTop, ∀ j, ((h n).val j).2 = (z.val j).2)
    (ht : ∀ j, Tendsto (fun n ↦ ((h n).val j).1) atTop (𝓝 (z.val j).1))
    (enter : ℕ → Fin 1 → ℝ≥0) (v : Fin 1 → ℝ≥0) (he : Tendsto enter atTop (𝓝 v))
    (T p : ℝ) :
    Tendsto (fun n ↦ remainingPulse T p (enter n) (h n)) atTop
      (𝓝 (remainingPulse T p v z)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hr : Tendsto (fun n ↦ (enter n i : ℝ)) atTop (𝓝 (v i : ℝ)) :=
    (show Continuous (fun z : Fin 1 → ℝ≥0 ↦ (z i : ℝ)) by fun_prop).tendsto v |>.comp he
  have ho := tendsto_real_toNNReal (hr.sub_const T)
  have hc : Tendsto
      (fun n ↦ if nextIndex z ≠ 0 ∧ (z.val (nextIndex z-1)).2 = Sum.inl i
        then (((h n).val (nextIndex z-1)).1+p-T).toNNReal else 0) atTop
      (𝓝 (if nextIndex z ≠ 0 ∧ (z.val (nextIndex z-1)).2 = Sum.inl i
        then ((z.val (nextIndex z-1)).1+p-T).toNNReal else 0)) := by
    split_ifs
    · exact tendsto_real_toNNReal (((ht (nextIndex z-1)).add_const p).sub_const T)
    · exact tendsto_const_nhds
  apply (ho.max hc).congr'
  filter_upwards [hl] with n hn
  have hn' := nextIndex_eq_of_labels (h n) z hn
  simp only [remainingPulse,hn',hn (nextIndex z-1)]

end
end MindFormal.A617Settling
