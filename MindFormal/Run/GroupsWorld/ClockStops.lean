import MindFormal.Run.StatePieces
set_option linter.style.header false

/-! Actual native record prefixes at arbitrary stopping times. These
lemmas use the native first-hit records, including hits at the cut itself. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]
  (R : PhysicalNativeReads N n V) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)

omit [Fintype V] [Fintype Λ] in
theorem knownAt_procRecords [Finite V] [Finite Λ] {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hXa : StronglyAdapted ℱ X) (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime ℱ θ) :
    KnownAt ℱ θ (emptyClocks N) (fun ω c ↦
      (⟨censorHistory (θ ω) (procRecord R pause hp hX H ω c),
        censorHistory_chronological _ (pathRecord_chronological R pause hp _ _ c)⟩ :
        {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})) := by
  intro t
  have hmin : Measurable[ℱ t] fun ω ↦ min (θ ω) t :=
    (hθ.min_const t).measurable_of_le fun ω ↦ min_le_right _ _
  have hr : ∀ c, Measurable[ℱ t] fun ω ↦ procRecord R pause hp hX (min t H) ω c := fun c ↦
    (measurable_procRecord R pause hp hXa hX (min t H) c).mono (ℱ.mono (min_le_left t H)) le_rfl
  have heq : (fun ω ↦ if θ ω ≤ t then (fun c ↦
        (⟨censorHistory (θ ω) (procRecord R pause hp hX H ω c),
          censorHistory_chronological _ (pathRecord_chronological R pause hp _ _ c)⟩ :
          {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})) else emptyClocks N) =
      fun ω ↦ if θ ω ≤ t then (fun c ↦
        (⟨censorHistory (min (θ ω) t) (procRecord R pause hp hX (min t H) ω c),
          censorHistory_chronological _ (pathRecord_chronological R pause hp _ _ c)⟩ :
          {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})) else emptyClocks N := by
    funext ω
    split_ifs with hle
    · funext c
      apply Subtype.ext
      change censorHistory (θ ω) (procRecord R pause hp hX H ω c) =
        censorHistory (min (θ ω) t) (procRecord R pause hp hX (min t H) ω c)
      rw [procRecord_le R pause hp hX (min_le_right t H), censorHistory_censorHistory,
        min_eq_left hle]
      apply censorHistory_congr (pathRecord_chronological R pause hp _ _ c)
      intro j hj
      constructor
      · intro hs
        refine le_min hs ?_
        rw [WithTop.coe_min]
        exact le_min (hs.trans hle) (procRecord_slotTime_le R pause hp hX H ω c j hj)
      · exact fun hs ↦ hs.trans (min_le_left _ _)
    · rfl
  rw [heq]
  let : MeasurableSpace Ω := ℱ t
  refine Measurable.ite (hθ t) (Measurable.of_eval fun c ↦ ?_) measurable_const
  exact (measurable_censorHistory.comp (hmin.prodMk (hr c))).subtype_mk

omit mΩ [Fintype V] [Fintype Λ] in
theorem procRecords_transfer {X Y : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hY : ∀ ω, Continuous fun t ↦ Y t ω)
    (H : ℝ≥0) {ω : Ω} {θ : WithTop ℝ≥0}
    (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ θ → Y t ω = X t ω)
    (c : Bool) (j : ℕ) (hf : SlotFull ((procRecord R pause hp hX H ω c).val j))
    (hθ : slotTime ((procRecord R pause hp hX H ω c).val j) ≤ θ) :
    (procRecord R pause hp hY H ω c).val j = (procRecord R pause hp hX H ω c).val j := by
  obtain ⟨p, _, hv, _, hpH⟩ := pathRecord_full R pause hp H.property
    (processPath hX H ω) c j hf
  change slotTime ((pathRecord R pause hp H.property (processPath hX H ω) c).val j) ≤ θ at hθ
  rw [hv] at hθ
  induction θ using WithTop.recTopCoe with
  | top =>
    exact pathRecord_transfer R pause hp H.property (processPath hX H ω) (processPath hY H ω)
      (a := H) (fun t _ ↦ (hag _ le_top).symm) c j hf (by rw [hv]; exact hpH)
  | coe θ =>
    apply pathRecord_transfer R pause hp H.property (processPath hX H ω) (processPath hY H ω)
      (a := θ) (fun t ht ↦ (hag _ (WithTop.coe_le_coe.mpr
        (Real.toNNReal_le_iff_le_coe.mpr ht))).symm) c j hf
    rw [hv]
    exact Real.toNNReal_le_iff_le_coe.mp (WithTop.coe_le_coe.mp hθ)

end
end MindFormal.GroupsWorld
