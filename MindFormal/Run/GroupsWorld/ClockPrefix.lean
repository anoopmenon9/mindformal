import MindFormal.Run.StateBridge
set_option linter.style.header false

/-! Restricting a native clock keeps the same events through the cut and
replaces the later next-event time by infinity. Full slot indices are bounded
separately on the two horizons; no common arbitrary count cap is presumed. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

def cutClock (H : ℝ≥0) (θ : WithTop ℝ≥0) : WithTop ℝ≥0 :=
  if θ ≤ H then θ else ⊤

theorem cutClock_le_iff (H : ℝ≥0) (θ : WithTop ℝ≥0) (t : ℝ≥0) :
    cutClock H θ ≤ t ↔ θ ≤ (min t H : ℝ≥0) := by
  rw [WithTop.coe_min, le_min_iff]
  unfold cutClock
  by_cases hθ : θ ≤ H
  · rw [ite_eq_left hθ]
    exact ⟨fun h ↦ ⟨h, hθ⟩, fun h ↦ h.1⟩
  · rw [ite_eq_right hθ]
    exact ⟨fun h ↦ False.elim ((not_le.mpr (WithTop.coe_lt_top t)) h),
      fun h ↦ False.elim (hθ h.2)⟩

theorem withTop_eq_of_le_coe_iff {x y : WithTop ℝ≥0}
    (h : ∀ t : ℝ≥0, x ≤ t ↔ y ≤ t) : x = y := by
  apply le_antisymm
  · induction y using WithTop.recTopCoe with
    | top => exact le_top
    | coe t => exact (h t).mpr le_rfl
  · induction x using WithTop.recTopCoe with
    | top => exact le_top
    | coe t => exact (h t).mp le_rfl

theorem cutClock_monotone (H : ℝ≥0) : Monotone (cutClock H) := by
  intro a b hab
  by_cases hb : b ≤ H
  · simp only [cutClock, ite_eq_left hb, ite_eq_left (hab.trans hb)]
    exact hab
  · simp only [cutClock, ite_eq_right hb, le_top]

@[simp] theorem cutClock_top (H : ℝ≥0) : cutClock H ⊤ = ⊤ := by
  unfold cutClock
  split_ifs <;> rfl

theorem cutClock_min (H : ℝ≥0) (a b : WithTop ℝ≥0) :
    cutClock H (min a b) = min (cutClock H a) (cutClock H b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (cutClock_monotone H hab)]
  · rw [min_eq_right hba, min_eq_right (cutClock_monotone H hba)]

theorem cutClock_max (H : ℝ≥0) (a b : WithTop ℝ≥0) :
    cutClock H (max a b) = max (cutClock H a) (cutClock H b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (cutClock_monotone H hab)]
  · rw [max_eq_left hba, max_eq_left (cutClock_monotone H hba)]

theorem cutClock_finsetInf {A : Type*} (H : ℝ≥0) (s : Finset A)
    (f : A → WithTop ℝ≥0) : cutClock H (s.inf f) = s.inf (fun a ↦ cutClock H (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.inf_insert]
    rw [cutClock_min, ih]

theorem cutClock_iInf {A : Type*} [Finite A] (H : ℝ≥0) (f : A → WithTop ℝ≥0) :
    cutClock H (⨅ a, f a) = ⨅ a, cutClock H (f a) := by
  let := Fintype.ofFinite A
  simpa [Finset.inf_eq_iInf] using cutClock_finsetInf H Finset.univ f

theorem min_cutClock (H : ℝ≥0) (θ : WithTop ℝ≥0) :
    min (cutClock H θ) H = min θ H := by
  by_cases hθ : θ ≤ H
  · rw [cutClock, ite_eq_left hθ]
  · rw [cutClock, ite_eq_right hθ, min_eq_right le_top,
      min_eq_right (not_le.mp hθ).le]

theorem full_censorHistory_iff {C : Type*} (θ : WithTop ℝ≥0)
    (h : FiniteActionHistory C) (j : ℕ) :
    SlotFull ((censorHistory θ h).val j) ↔ SlotFull (h.val j) ∧ slotTime (h.val j) ≤ θ := by
  rw [censorHistory_val]
  by_cases ht : slotTime (h.val j) ≤ θ <;> simp [ht, SlotFull, emptyActionSlot]

def cutClocks {N : ℕ} (H : ℝ≥0) (h : ClockHistories N) : ClockHistories N :=
  fun c ↦ ⟨censorHistory H (h c).val, censorHistory_chronological H (h c).property⟩

theorem actionPast_censorHistory {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) {H : ℝ≥0} {t : ℝ≥0} (ht : t ≤ H) :
    actionPast t (censorHistory H h) = actionPast t h := by
  apply actionPast_eq_of_accept (b := (H : WithTop ℝ≥0))
    (censorHistory_chronological _ hh) hh
  · intro j hj
    exact ite_eq_left ((full_censorHistory_iff _ _ _).mp hj).2
  · intro j hj hlt
    exact (full_censorHistory_iff _ _ _).mpr ⟨hj, hlt.le⟩
  · exact WithTop.coe_le_coe.mpr ht

theorem historyPulse_censorHistory {C : Type*} (h : FiniteActionHistory C)
    (ρ : ℝ) {H : ℝ≥0} {t : ℝ≥0} (ht : t ≤ H) :
    historyPulse ρ (censorHistory H h) t = historyPulse ρ h t := by
  funext i
  have he : (∃ k, ((censorHistory H h).val k).2 = Sum.inl i ∧
      ((censorHistory H h).val k).1 ≤ t ∧ t < ((censorHistory H h).val k).1 + ρ) ↔
      (∃ k, (h.val k).2 = Sum.inl i ∧ (h.val k).1 ≤ t ∧ t < (h.val k).1 + ρ) := by
    constructor
    · rintro ⟨k, hk, hk1, hk2⟩
      have hf : SlotFull ((censorHistory H h).val k) := by
        intro he
        have hbad := hk.symm.trans he
        cases hbad
      have hv := censorHistory_val H h k
      rw [ite_eq_left ((full_censorHistory_iff _ _ _).mp hf).2] at hv
      exact ⟨k, hv ▸ hk, hv ▸ hk1, hv ▸ hk2⟩
    · rintro ⟨k, hk, hk1, hk2⟩
      have hle : slotTime (h.val k) ≤ (H : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr
          (hk1.trans (by exact_mod_cast ht)))
      have hv := censorHistory_val H h k
      rw [ite_eq_left hle] at hv
      exact ⟨k, hv ▸ hk, hv ▸ hk1, hv ▸ hk2⟩
  unfold historyPulse
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (he.mp h1) h2
  · exact absurd (he.mpr h2) h1
  · rfl

theorem firstNew_cutClocks {N : ℕ} (H : ℝ≥0) (r h : ClockHistories N)
    (cS cT : ℕ)
    (hcS : ∀ c j, SlotFull (((cutClocks H r) c).val.val j) → j < cS)
    (hcT : ∀ c j, SlotFull ((r c).val.val j) → j < cT)
    (hsub : ∀ c j, SlotFull ((h c).val.val j) → (h c).val.val j = (r c).val.val j) :
    firstNew cS (cutClocks H r) (cutClocks H h) = cutClock H (firstNew cT r h) := by
  apply withTop_eq_of_le_coe_iff
  intro t
  rw [cutClock_le_iff, firstNew_le_iff, firstNew_le_iff]
  constructor
  · rintro ⟨c, j, _, hf, hn, htime⟩
    have hf' := (full_censorHistory_iff _ _ _).mp hf
    have hv : ((cutClocks H r) c).val.val j = (r c).val.val j :=
      ite_eq_left hf'.2
    refine ⟨c, j, hcT c j hf'.1, hf'.1, ?_, ?_⟩
    · intro hfull
      apply hn
      apply (full_censorHistory_iff _ _ _).mpr
      exact ⟨hfull, by rw [hsub c j hfull]; exact hf'.2⟩
    · rw [hv] at htime
      rw [WithTop.coe_min]
      exact le_min htime hf'.2
  · rintro ⟨c, j, _, hf, hn, htime⟩
    have htH : slotTime ((r c).val.val j) ≤ (H : WithTop ℝ≥0) :=
      htime.trans (WithTop.coe_le_coe.mpr (min_le_right t H))
    have hfs : SlotFull (((cutClocks H r) c).val.val j) :=
      (full_censorHistory_iff _ _ _).mpr ⟨hf, htH⟩
    refine ⟨c, j, hcS c j hfs, hfs, ?_, ?_⟩
    · intro hfull
      exact hn ((full_censorHistory_iff _ _ _).mp hfull).1
    · change slotTime ((censorHistory H (r c).val).val j) ≤ t
      rw [censorHistory_val, ite_eq_left htH]
      exact htime.trans (WithTop.coe_le_coe.mpr (min_le_left t H))

end
end MindFormal.GroupsWorld
