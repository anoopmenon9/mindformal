import MindFormal.Example.A678NativeEncounter.ReceivedWitness

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter.ReceivedWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {partner : A} {kind reached : Bool}
  {r : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) partner kind reached) hB}
  (L : r.Regulator)

/-- The native entry guard is derived from the constructed initial state. -/
theorem entry_guard : ∀ᵐ ω ∂μ, ∀ (H : ℝ≥0) (a : A),
    L.observed.nativeGuard H ω a false 0 0 =
      if a = partner then (if reached then 0 else -1 / 2) - (if kind then -1 else 0) else 0 := by
  filter_upwards [r.initial] with ω hz H a
  dsimp only [ObservedContinuation.nativeGuard]
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨le_rfl, H.coe_nonneg⟩]
  simp only [retractPath, processPath, ContinuousMap.coe_mk, Real.toNNReal_zero]
  change (mind (if a = partner then kind else false)).reads.guards false
    (physicalRetract (r.path a 0 ω)) 0 = _
  rw [hz a]
  by_cases ha : a = partner
  · simp only [group, ha, ite_true]
    cases kind <;> cases reached <;>
      norm_num [mind, start, PhysicalNativeReads.guards, UnconfinedLearning.reads,
        physicalReadState, physicalRetract, mindValue]
  · simp only [group, ha, ite_false]
    norm_num [mind, PhysicalNativeReads.guards, UnconfinedLearning.reads,
      physicalReadState, physicalRetract, mindValue]

/-- A qualifying entry is the literal first native event. -/
theorem at_entry (H : ℝ≥0) (ω : Ω) (a : A)
    (hg : 0 ≤ L.observed.nativeGuard H ω a false 0 0) :
    (L.observed.nativeSearch H ω a false 0).event = some (0, 0) := by
  have hrelease : L.observed.nativeRelease H ω a false 0 = 0 := by
    rw [ObservedContinuation.nativeRelease, (L.observed.nativeSchedule H ω a false).initial_release]
    simp only [PrimitiveGroup.NativeContinuation.Regulator.observed, group, NNReal.coe_zero,
      max_self]
  obtain ⟨t, ht, he⟩ := native_first_certificate
    (L.observed.nativeSearch H ω a false 0) 0
    (L := 0) (U := 0) (by rw [hrelease]) H.coe_nonneg
    (fun s hs hlt _ ↦ by rw [hrelease] at hs; linarith) hg
    (by intro s hs j hj; exact False.elim (hj (Subsingleton.elim _ _)))
  have hzero : t = 0 := le_antisymm ht.2 ht.1
  simpa only [hzero] using he

/-- Every reached experiment shorter than the positive refractory period
has the same complete partner action record, not just the same label. -/
theorem reached_record (r : PrimitiveGroup.NativeContinuation
    (group (μ := μ) (ℱ := ℱ) partner kind true) hB) (L : r.Regulator)
    (H : ℝ≥0) (hH : (H : ℝ) < 2) :
    ∀ᵐ ω ∂μ, ∀ a k, (L.observed.records H ω a false).val.val k =
      if k = 0 then (0, Sum.inl 0) else emptyActionSlot (Fin 1) := by
  filter_upwards [entry_guard L] with ω hg a k
  rw [L.observed.native_record_slot]
  by_cases hk : k = 0
  · subst k
    have hguard : 0 ≤ L.observed.nativeGuard H ω a false 0 0 := by
      rw [hg H a]
      split_ifs <;> norm_num at *
    rw [at_entry L H ω a hguard]
    simp
  · have he : (L.observed.nativeSearch H ω a false k).event = none := by
      cases he : (L.observed.nativeSearch H ω a false k).event with
      | none => rfl
      | some p =>
        have hc := native_event_index_cap (L.observed.nativeSchedule H ω a false) he
        have hp : (L.observed.member a).pause false = 2 := rfl
        rw [hp, Nat.floor_eq_zero.mpr (by linarith : (H : ℝ) / 2 < 1)] at hc
        exact False.elim (hk (Nat.eq_zero_of_le_zero hc))
    simp only [he, hk, ite_false]

/-- Both groups' actual causal returns agree whenever their complete
available partner action records agree. -/
theorem received_input_equal
    {s : PrimitiveGroup.NativeContinuation
      (group (μ := μ) (ℱ := ℱ) partner (!kind) true) hB}
    (K : s.Regulator) (H : ℝ≥0) (ω : Ω)
    (hh : L.observed.records H ω partner false = K.observed.records H ω partner false) :
    ∀ t ≤ H, L.observed.input t ω = K.observed.input t ω := by
  intro t ht
  change r.rawInput t ω = s.rawInput t ω
  rw [r.rawInput_horizon ht ω, s.rawInput_horizon ht ω]
  change (fun a i ↦ UnconfinedLearning.bitRead
    (actionPast t (L.observed.records H ω partner false).val)) =
      fun a i ↦ UnconfinedLearning.bitRead
        (actionPast t (K.observed.records H ω partner false).val)
  rw [hh]

end
end MindFormal.A678NativeEncounter.ReceivedWitness
