import MindFormal.Example.GroupsTrade.World
import MindFormal.Run.GroupsWorld.NativeMemberBridge
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! Native first-hit certificates for the prepared feasibility instance.
The complete original-ground continuation runs through the endpoint;
positive refractory spacing protects the transfer without a noise-free path. -/

namespace MindFormal.GroupsTrade
noncomputable section
open GroupsWorld ContractPresentation Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def endpoint : ℝ≥0 := 1/100

theorem endpoint_lt_pause (a c : Bool) : (endpoint : ℝ) < (trader a).pause c := by
  cases c
  · change (1/100 : ℝ) < horizon
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 16 by norm_num)
    change (1/100 : ℝ) < Real.log 16
    norm_num at h
    linarith
  · norm_num [endpoint, trader, mind]

theorem prepared_qualifies (a c : Bool) :
    0 ≤ (trader a).reads.guards c (prepared a) 0 := by
  cases c
  · have ho : (trader a).reads.outputs 0 = true := by rfl
    change 0 ≤ if (trader a).reads.outputs 0 then
      (trader a).reads.scores false (prepared a) 0 - (3/10 : ℚ) else -1
    rw [ho, ite_eq_left rfl, prepared_scores]
    cases a <;> norm_num
  · change 0 ≤ min (mindActivity (prepared a).val 0 - (1/20 : ℚ))
      ((trader a).reads.scores true (prepared a) 0 - (1/10 : ℚ))
    rw [prepared_scores]
    cases a <;> norm_num [prepared, mindActivity, epsilon]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {initialTarget : Bool}

abbrev Continuation := PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) initialTarget) hB

def schedule (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (H : ℝ≥0) (ω : Ω) (a c : Bool) :=
  carriedPathSchedule (trader a).reads (trader a).pause (admission a).pause_positive
    (fun _ ↦ 0) H.coe_nonneg
    (processPath (r.continuous a) H ω) c

theorem opening_physical (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (H : ℝ≥0) (ω : Ω) (a : Bool) (hi : r.path a 0 ω = (prepared a).val) :
    (retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0 = prepared a := by
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨le_rfl, H.coe_nonneg⟩]
  change physicalRetract (r.path a (Real.toNNReal 0) ω) = prepared a
  rw [Real.toNNReal_zero, hi]
  exact Subtype.ext (physicalRetract_of_physical (prepared a).property)

theorem opening_event (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (H : ℝ≥0) (ω : Ω) (a c : Bool) (hi : r.path a 0 ω = (prepared a).val) :
    ((schedule r H ω a c).search 0).event = some (0, 0) := by
  let S := schedule r H ω a c
  have hq : 0 ≤ residualGuard 0 (fun t ↦ (trader a).reads.guards c
      ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg t)) 0 0 := by
    unfold residualGuard
    change 0 ≤ min ((trader a).reads.guards c
      ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg 0) 0) (0 - 0)
    rw [opening_physical r H ω a hi]
    exact le_min (prepared_qualifies a c) (by norm_num)
  obtain ⟨t, ht, he⟩ := native_first_certificate (S.search 0) 0 (L := 0) (U := 0)
    (by rw [S.initial_release]) H.coe_nonneg
    (fun s hs hlt _ ↦ by rw [S.initial_release] at hs; linarith) hq (by
      intro t ht j hj _
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      refine ⟨hq, ?_⟩
      rw [opening_physical r H ω a hi, prepared_scores, prepared_scores]
      simp only [ite_eq_right hj]
      cases a <;> cases c <;> norm_num [epsilon])
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  simpa only [ht0] using he

theorem record_slot (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (H : ℝ≥0) (ω : Ω) (a c : Bool) (j : ℕ) :
    (r.records H ω a c).val.val j =
      match ((schedule r H ω a c).search j).event with
      | none => emptyActionSlot (Fin 12) | some p => (p.1, Sum.inl p.2) := by
  dsimp only [PrimitiveGroup.NativeContinuation.records, carriedProcRecords, carriedPathRecords]
  rw [carriedPathRecord_val]
  have he := native_schedule_events_unique
    (carriedPathSchedule ((group (μ := μ) (ℱ := ℱ) initialTarget).member a).reads
      ((group (μ := μ) (ℱ := ℱ) initialTarget).member a).pause
      ((group (μ := μ) (ℱ := ℱ) initialTarget).admission a).pause_positive
      ((group (μ := μ) (ℱ := ℱ) initialTarget).release a ω) H.property
      (processPath (r.continuous a) H ω) c) (schedule r H ω a c) j
  rw [he]
  cases hf : ((schedule r H ω a c).search j).event <;> rfl

theorem opening_record (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (H : ℝ≥0) (ω : Ω) (a c : Bool) (hi : r.path a 0 ω = (prepared a).val) :
    (r.records H ω a c).val.val 0 = (0, Sum.inl 0) := by
  rw [record_slot, opening_event r H ω a c hi]

theorem no_later_event (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (ω : Ω) (a c : Bool) (j : ℕ) (hj : 1 ≤ j) :
    ((schedule r endpoint ω a c).search j).event = none := by
  cases he : ((schedule r endpoint ω a c).search j).event with
  | none => rfl
  | some p =>
    have hl := native_event_time_lower (schedule r endpoint ω a c) j p.1 p.2 he
    have hu := ((schedule r endpoint ω a c).search j).attained p.1 p.2 he
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hp := (admission a).pause_positive c
    have hm := mul_le_mul_of_nonneg_right hj' hp.le
    have he := endpoint_lt_pause a c
    linarith

theorem actual_two_clocks (r : Continuation (hB := hB) (initialTarget := initialTarget)) :
    ∀ᵐ ω ∂μ, ∀ a c,
      (r.records endpoint ω a c).val.val 0 = (0, Sum.inl 0) ∧
      ∀ j, 1 ≤ j → (r.records endpoint ω a c).val.val j = emptyActionSlot (Fin 12) := by
  filter_upwards [r.initial] with ω hi a c
  refine ⟨opening_record r endpoint ω a c (hi a), fun j hj ↦ ?_⟩
  rw [record_slot, no_later_event r ω a c j hj]

end
end MindFormal.GroupsTrade
