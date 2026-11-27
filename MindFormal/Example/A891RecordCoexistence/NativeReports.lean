import MindFormal.Example.A891RecordCoexistence.CompleteContrast
import MindFormal.Tools.A891RecordCoexistence.Timing
import MindFormal.Run.A630TwoRaces.NativePaths

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A891RecordCoexistence.Native
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld PageReductions
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := fun _ ↦ 1) (n := fun _ ↦ 2)
    (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB)
  (hmember : ∀ a, E.observed.member a = mind)

include hmember

theorem complete_action_guard (a : A) (ω : Ω) (t : ℝ) (ht : t ∈ Icc 0 1)
    (hp : PhysicalMindState (E.observed.path a t.toNNReal ω)) (i : Fin 1) :
    E.observed.nativeGuard 1 ω a false t i =
      contrast (E.observed.path a t.toNNReal ω)-1 := by
  have hi : i = 0 := Fin.eq_zero i
  subst i
  unfold ObservedContinuation.nativeGuard
  rw [ContinuousMap.coe_IccExtend,
    Set.IccExtend_of_mem (show (0:ℝ) ≤ ((1:ℝ≥0):ℝ) from by norm_num) _ ht]
  change (E.observed.member a).reads.guards false
    (physicalRetract (E.observed.path a t.toNNReal ω)) 0 = _
  rw [hmember a]
  change contrast (physicalRetract (E.observed.path a t.toNNReal ω)).val-1 = _
  rw [physicalRetract_of_physical hp]

/-- Full native V, including its literal first mark and inclusive deadline.
The two reception labels select only bounded causal input levels. -/
theorem complete_first_actions (floor : A674GeneralNoise.FloorOnly E)
    (hstart : ∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = start.val)
    (label : Ω → A → Bool)
    (hu : ∀ t ω a, E.observed.input t ω a 0 = Timing.level (label ω a))
    (hrelease : ∀ a ω c, E.observed.release a ω c = 0) :
    ∀ᵐ ω ∂μ, ∀ a, (E.observed.records 1 ω a false).val.val 0 =
      (Timing.latency (label ω a), Sum.inl 0) := by
  filter_upwards [complete_contrast E hmember floor hstart
    (fun ω a ↦ Timing.level (label ω a)) hu, E.observed.physical] with ω hc hp a
  let S := A630TwoRaces.firstSearch E.observed 1 ω a false (hrelease a ω false)
  have htime := Timing.latency_bounds (label ω a)
  have he : S.event = some (Timing.latency (label ω a),0) := by
    apply (native_event_iff S 0).mpr
    refine ⟨htime.1.le, htime.2.le, ?_, ?_, ?_, ?_⟩
    · rw [complete_action_guard E hmember a ω _ ⟨htime.1.le, htime.2.le⟩ (hp a _) 0]
      rw [hc a _ (Real.toNNReal_le_iff_le_coe.mpr htime.2.le),
        Real.coe_toNNReal _ htime.1.le, Timing.at_latency, sub_self]
    · intro t ht htt i
      rw [complete_action_guard E hmember a ω t ⟨ht, htt.le.trans htime.2.le⟩ (hp a _) i]
      rw [hc a _ (Real.toNNReal_le_iff_le_coe.mpr (htt.le.trans htime.2.le)),
        Real.coe_toNNReal _ ht]
      exact sub_neg.mpr (Timing.before_latency _ htt)
    · intro i _
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact le_rfl
    · intro i _ _
      exact Fin.zero_le i
  rw [E.observed.native_record_slot,
    ← A630TwoRaces.firstSearch_event E.observed 1 ω a false (hrelease a ω false)]
  dsimp only [S] at he
  rw [he]

/-- Native IV is live at entry, with its original awareness and attention
requirements. It is neither suppressed nor replaced by a prescribed pulse. -/
theorem complete_first_focus
    (hstart : ∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = start.val)
    (hrelease : ∀ a ω c, E.observed.release a ω c = 0) :
    ∀ᵐ ω ∂μ, ∀ a, (E.observed.records 1 ω a true).val.val 0 = (0,Sum.inl 0) := by
  filter_upwards [hstart] with ω hs a
  let S := A630TwoRaces.firstSearch E.observed 1 ω a true (hrelease a ω true)
  have he : S.event = some (0,0) := by
    apply (native_event_iff S 0).mpr
    refine ⟨le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩
    · unfold ObservedContinuation.nativeGuard
      rw [ContinuousMap.coe_IccExtend,
        Set.IccExtend_of_mem (by norm_num) _ (by constructor <;> norm_num)]
      simp only [retractPath, processPath, ContinuousMap.coe_mk,
        Real.toNNReal_zero]
      change 0 ≤ (E.observed.member a).reads.guards true
        (physicalRetract (E.observed.path a 0 ω)) 0
      rw [hs a, hmember a]
      change (0:ℝ) ≤ min
        (mindActivity (physicalRetract start.val).val 0-1/5)
        (mindActivity (physicalRetract start.val).val 0-1/5)
      rw [physicalRetract_of_physical start.property]
      norm_num [start, mindActivity]
    · intro t ht htt _
      exact False.elim ((not_lt_of_ge ht) htt)
    · intro i _
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact le_rfl
    · intro i _ _
      exact Fin.zero_le i
  rw [E.observed.native_record_slot,
    ← A630TwoRaces.firstSearch_event E.observed 1 ω a true (hrelease a ω true)]
  dsimp only [S] at he
  rw [he]

end
end MindFormal.A891RecordCoexistence.Native
