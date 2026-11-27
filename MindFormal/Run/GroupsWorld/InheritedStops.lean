import MindFormal.Run.GroupsWorld.InheritedProcess
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Stopped prefixes and successive switch times for the inherited clocks.
The entering durations are known at zero, and no future qualification is
used to make a record available early. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} {N n : ℕ} {V Λ : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ}
  (R : PhysicalNativeReads N n V) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
  (remaining : Ω → Bool → ℝ≥0)

def carriedStepTime {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (cap : ℕ) (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (ω : Ω) :
    WithTop ℝ≥0 :=
  max (θ ω) (firstNew cap (carriedProcRecords R pause hp remaining hX H ω) (h ω))

/-- 02.12: the accepted records at the next switch: the process's records censored there. -/
def carriedStepHist {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (cap : ℕ) (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (ω : Ω) :
    ClockHistories N := fun c ↦
  ⟨censorHistory (carriedStepTime R pause hp remaining hX H cap θ h ω)
      (carriedProcRecord R pause hp remaining hX H ω c),
    censorHistory_chronological _
          (carriedPathRecord_chronological R pause hp (remaining ω) _ _ c)⟩

theorem carriedProcRecord_min_full {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (t H : ℝ≥0) (ω : Ω) (c : Bool) (j : ℕ) :
    SlotFull ((carriedProcRecord R pause hp remaining hX (min t H) ω c).val j) ↔
      SlotFull ((carriedProcRecord R pause hp remaining hX H ω c).val j) ∧
        slotTime ((carriedProcRecord R pause hp remaining hX H ω c).val j) ≤ t := by
  rw [carriedProcRecord_le R pause hp remaining hX (min_le_right t H), censorHistory_val]
  by_cases hf : SlotFull ((carriedProcRecord R pause hp remaining hX H ω c).val j)
  · obtain ⟨p, -, hv, -, hpH⟩ := carriedPathRecord_full R pause hp (remaining ω) H.property
      (processPath hX H ω) c j hf
    have hH : slotTime ((carriedProcRecord R pause hp remaining hX H ω c).val j) ≤
        (H : WithTop ℝ≥0) := by
      change slotTime ((carriedPathRecord R pause hp (remaining ω) H.property
        (processPath hX H ω) c).val j) ≤ _
      rw [hv, slotTime]
      exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hpH)
    by_cases ht : slotTime ((carriedProcRecord R pause hp remaining hX H ω c).val j) ≤ t
    · rw [ite_eq_left (by rw [WithTop.coe_min]; exact le_min ht hH)]
      exact ⟨fun h ↦ ⟨h, ht⟩, fun h ↦ h.1⟩
    · rw [ite_eq_right (fun h' ↦ ht (h'.trans (by rw [WithTop.coe_min]; exact min_le_left _ _)))]
      constructor
      · intro h
        exact absurd h (by simp [SlotFull, emptyActionSlot])
      · intro h
        exact absurd h.2 ht
  · constructor
    · intro h
      split_ifs at h
      · exact absurd h hf
      · simp [SlotFull, emptyActionSlot] at h
    · exact fun h ↦ absurd h.1 hf

theorem carriedIsStoppingTime_stepTime [Finite V] [Finite Λ] {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hr : Measurable[ℱ 0] remaining) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (cap : ℕ)
    {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime ℱ θ) {h : Ω → ClockHistories N}
    (hh : KnownAt ℱ θ (emptyClocks N) h) :
    IsStoppingTime ℱ (carriedStepTime R pause hp remaining hX H cap θ h) := by
  classical
  intro t
  set h' := fun ω ↦ if θ ω ≤ t then h ω else emptyClocks N
  set r := fun ω c ↦ carriedProcRecord R pause hp remaining hX (min t H) ω c
  have hr : ∀ c j, Measurable[ℱ t] fun ω ↦ (r ω c).val j := fun c j ↦
    ((measurable_pi_apply j).comp measurable_subtype_coe).comp
      ((measurable_carriedProcRecord R pause hp remaining hr hXa hX (min t H) c).mono
        (ℱ.mono (min_le_left t H)) le_rfl)
  have hset : {ω | carriedStepTime R pause hp remaining hX H cap θ h ω ≤ t} = {ω | θ ω ≤ t} ∩
      ⋃ c : Bool, ⋃ j ∈ Finset.range cap,
        ({ω | SlotFull ((r ω c).val j)} ∩ {ω | ¬ SlotFull ((h' ω c).val.val j)}) := by
    ext ω
    simp only [carriedStepTime, max_le_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
      Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨hθt, hf⟩
      obtain ⟨c, j, hj, hfull, hnew, hle⟩ := (firstNew_le_iff cap _ _ t).mp hf
      refine ⟨hθt, c, j, hj,
        (carriedProcRecord_min_full R pause hp remaining hX t H ω c j).mpr ⟨hfull, hle⟩, ?_⟩
      simp only [h', hθt, ite_true]
      exact hnew
    · rintro ⟨hθt, c, j, hj, hfull, hnew⟩
      refine ⟨hθt, (firstNew_le_iff cap _ _ t).mpr ⟨c, j, hj, ?_⟩⟩
      obtain ⟨h1, h2⟩ := (carriedProcRecord_min_full R pause hp remaining hX t H ω c j).mp hfull
      simp only [h', hθt, ite_true] at hnew
      exact ⟨h1, hnew, h2⟩
  rw [hset]
  refine (hθ t).inter (MeasurableSet.iUnion fun c ↦ MeasurableSet.biUnion (Set.to_countable _)
    fun j _ ↦ ?_)
  exact (measurableSet_slotFull (m := ℱ t) (hr c j)).inter
    (measurableSet_slotFull (m := ℱ t) (measurable_slot (m := ℱ t) (hh t) c j)).compl

/-- A full slot of the record on `[0, H]` is at or before `H`. -/
theorem carriedProcRecord_slotTime_le {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (ω : Ω) (c : Bool) (j : ℕ)
    (hf : SlotFull ((carriedProcRecord R pause hp remaining hX H ω c).val j)) :
    slotTime ((carriedProcRecord R pause hp remaining hX H ω c).val j) ≤ (H : WithTop ℝ≥0) := by
  obtain ⟨p, -, hv, -, hpH⟩ := carriedPathRecord_full R pause hp (remaining ω) H.property
      (processPath hX H ω) c j hf
  change slotTime ((carriedPathRecord R pause hp (remaining ω) H.property
    (processPath hX H ω) c).val j) ≤ _
  rw [hv, slotTime]
  exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hpH)

theorem carriedKnownAt_procRecords [Finite V] [Finite Λ] {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hr : Measurable[ℱ 0] remaining) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime ℱ θ) :
    KnownAt ℱ θ (emptyClocks N) (fun ω c ↦
      (⟨censorHistory (θ ω) (carriedProcRecord R pause hp remaining hX H ω c),
        censorHistory_chronological _
          (carriedPathRecord_chronological R pause hp (remaining ω) _ _ c)⟩ :
        {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})) := by
  intro t
  have hmin : Measurable[ℱ t] fun ω ↦ min (θ ω) t :=
    (hθ.min_const t).measurable_of_le fun ω ↦ min_le_right _ _
  have hr : ∀ c, Measurable[ℱ t] fun ω ↦
      carriedProcRecord R pause hp remaining hX (min t H) ω c := fun c ↦
    (measurable_carriedProcRecord R pause hp remaining hr hXa hX (min t H) c).mono
      (ℱ.mono (min_le_left t H)) le_rfl
  have heq : (fun ω ↦ if θ ω ≤ t then (fun c ↦
        (⟨censorHistory (θ ω) (carriedProcRecord R pause hp remaining hX H ω c),
          censorHistory_chronological _
          (carriedPathRecord_chronological R pause hp (remaining ω) _ _ c)⟩ :
          {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})) else emptyClocks N) =
      fun ω ↦ if θ ω ≤ t then (fun c ↦
        (⟨censorHistory (min (θ ω) t) (carriedProcRecord R pause hp remaining hX (min t H) ω c),
          censorHistory_chronological _
          (carriedPathRecord_chronological R pause hp (remaining ω) _ _ c)⟩ :
          {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})) else emptyClocks N := by
    funext ω
    split_ifs with hle
    · funext c
      apply Subtype.ext
      change censorHistory (θ ω) (carriedProcRecord R pause hp remaining hX H ω c) =
        censorHistory (min (θ ω) t) (carriedProcRecord R pause hp remaining hX (min t H) ω c)
      rw [carriedProcRecord_le R pause hp remaining hX (min_le_right t H),
        censorHistory_censorHistory,
        min_eq_left hle]
      apply censorHistory_congr (carriedPathRecord_chronological R pause hp (remaining ω) _ _ c)
      intro j hj
      constructor
      · intro hs
        refine le_min hs ?_
        rw [WithTop.coe_min]
        exact le_min (hs.trans hle)
          (carriedProcRecord_slotTime_le R pause hp remaining hX H ω c j hj)
      · exact fun hs ↦ hs.trans (min_le_left _ _)
    · rfl
  rw [heq]
  let : MeasurableSpace Ω := ℱ t
  refine Measurable.ite (hθ t) (Measurable.of_eval fun c ↦ ?_) measurable_const
  exact (measurable_censorHistory.comp (hmin.prodMk (hr c))).subtype_mk

omit mΩ in
theorem carriedProcRecords_transfer {X Y : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hY : ∀ ω, Continuous fun t ↦ Y t ω)
    (H : ℝ≥0) {ω : Ω} {θ : WithTop ℝ≥0}
    (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ θ → Y t ω = X t ω)
    (c : Bool) (j : ℕ) (hf : SlotFull ((carriedProcRecord R pause hp remaining hX H ω c).val j))
    (hθ : slotTime ((carriedProcRecord R pause hp remaining hX H ω c).val j) ≤ θ) :
    (carriedProcRecord R pause hp remaining hY H ω c).val j =
      (carriedProcRecord R pause hp remaining hX H ω c).val j := by
  obtain ⟨p, _, hv, _, hpH⟩ := carriedPathRecord_full R pause hp (remaining ω) H.property
    (processPath hX H ω) c j hf
  change slotTime ((carriedPathRecord R pause hp (remaining ω) H.property
    (processPath hX H ω) c).val j) ≤ θ at hθ
  rw [hv] at hθ
  induction θ using WithTop.recTopCoe with
  | top =>
    exact carriedPathRecord_transfer R pause hp (remaining ω) H.property
      (processPath hX H ω) (processPath hY H ω)
      (a := H) (fun t _ ↦ (hag _ le_top).symm) c j hf (by rw [hv]; exact hpH)
  | coe θ =>
    apply carriedPathRecord_transfer R pause hp (remaining ω) H.property
      (processPath hX H ω) (processPath hY H ω)
      (a := θ) (fun t ht ↦ (hag _ (WithTop.coe_le_coe.mpr
        (Real.toNNReal_le_iff_le_coe.mpr ht))).symm) c j hf
    rw [hv]
    exact Real.toNNReal_le_iff_le_coe.mp (WithTop.coe_le_coe.mp hθ)


end
end MindFormal.GroupsWorld
