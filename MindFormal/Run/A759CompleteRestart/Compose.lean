import MindFormal.Run.A699Shared.CutWorld
import MindFormal.Run.A699Shared.OnsetCarry
import MindFormal.Run.ResidualClockSplice

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The outgoing retained clocks of a cut continuation.

Cutting the elapsed continuation at a later elapsed time gives exactly the
entering data of the original run cut at the sum of the two times: the same
physical state, the same remaining action and focus releases, and the same
live attention pulses. This is the minds' part of the complete retained-state
update; it is proved from the native records, using that native events of one
clock are separated by a full pause. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory GroupsWorld A699Shared RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

section History
variable {C : Type*}

theorem slot_before_or_empty {s : ActionSlot C} {t : ℝ} (h : s.1 < t ∨ s = emptyActionSlot C) :
    (if s.1 < t then s else emptyActionSlot C) = s := by
  rcases h with h | h
  · simp [h]
  · split_ifs <;> simp [h]

theorem shift_slot_before (c Δ : ℝ) (s : ActionSlot C) (hs : s.1 < Δ) :
    (shiftActionSlot c s).1 < c + Δ ∨ shiftActionSlot c s = emptyActionSlot C := by
  unfold shiftActionSlot
  rcases s with ⟨x, y⟩
  cases y with
  | inl i => exact Or.inl (by simp only at hs ⊢; linarith)
  | inr u => exact Or.inr rfl

/-- Restricting a join of a strict past and a strict future window to the
end of that window changes nothing. -/
theorem actionPast_join_window (c Δ : ℝ) (hΔ : 0 ≤ Δ) (P F : FiniteActionHistory C)
    (hP : ∀ k, (P.val k).1 < c ∨ P.val k = emptyActionSlot C) :
    actionPast (c + Δ) (joinHistory c P (actionPast Δ F)) =
      joinHistory c P (actionPast Δ F) := by
  apply Subtype.ext
  funext k
  change (if ((joinHistory c P (actionPast Δ F)).val k).1 < c + Δ then _ else _) = _
  apply slot_before_or_empty
  by_cases hk : k < nextIndex P
  · simp only [joinHistory, hk, ite_true]
    rcases hP k with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr h
  · simp only [joinHistory, hk, ite_false, actionPast]
    split_ifs with ht
    · exact shift_slot_before c Δ _ ht
    · exact Or.inr rfl

theorem last_occupied (h : FiniteActionHistory C) (hn : nextIndex h ≠ 0) :
    ∃ i, (h.val (nextIndex h - 1)).2 = .inl i := by
  have hm := nextIndex_minimal h (show nextIndex h - 1 < nextIndex h by omega)
  cases he : (h.val (nextIndex h - 1)).2 with
  | inl i => exact ⟨i, rfl⟩
  | inr u => cases u; exact False.elim (hm he)

/-- The last slot of a join: the translated last future act, or else the
last past act. -/
theorem join_last (c : ℝ) (P F : FiniteActionHistory C) :
    nextIndex (joinHistory c P F) = nextIndex P + nextIndex F ∧
    (nextIndex F ≠ 0 → ∀ i, (F.val (nextIndex F - 1)).2 = .inl i →
      (joinHistory c P F).val (nextIndex P + nextIndex F - 1) =
        (c + (F.val (nextIndex F - 1)).1, .inl i)) ∧
    (nextIndex F = 0 → nextIndex P ≠ 0 →
      (joinHistory c P F).val (nextIndex P + nextIndex F - 1) = P.val (nextIndex P - 1)) := by
  refine ⟨nextIndex_joinHistory c P F, ?_, ?_⟩
  · intro hF i hi
    have hk : ¬nextIndex P + nextIndex F - 1 < nextIndex P := by omega
    have hs : nextIndex P + nextIndex F - 1 - nextIndex P = nextIndex F - 1 := by omega
    simp only [joinHistory, hk, ite_false, hs, shiftActionSlot, hi]
  · intro hF hP
    rw [hF, add_zero]
    simp only [joinHistory, show nextIndex P - 1 < nextIndex P by omega, ite_true]

end History

section Clocks
variable {N : ℕ}

theorem nnreal_eq_of_lt_iff {a b : ℝ≥0} (h : ∀ t : ℝ, 0 ≤ t → (t < a ↔ t < b)) : a = b := by
  apply le_antisymm
  · by_contra hlt
    have hba : (b : ℝ) < a := by exact_mod_cast lt_of_not_ge hlt
    exact lt_irrefl _ ((h b b.coe_nonneg).mp hba)
  · by_contra hlt
    have hab : (a : ℝ) < b := by exact_mod_cast lt_of_not_ge hlt
    exact lt_irrefl _ ((h a a.coe_nonneg).mpr hab)

theorem lt_remainingRelease (H ρ : ℝ) (r0 : ℝ≥0) (h : FiniteActionHistory (Fin N))
    {t : ℝ} (ht : 0 ≤ t) :
    t < (remainingRelease H ρ r0 h : ℝ) ↔ H + t < max (r0 : ℝ) (release ρ h) := by
  rw [remainingRelease, Real.coe_toNNReal', lt_max_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; exact Or.inl (by linarith)

theorem lt_remainingPulse (H ρ : ℝ) (p0 : Fin N → ℝ≥0) (h : FiniteActionHistory (Fin N))
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    t < (remainingPulse H ρ p0 h i : ℝ) ↔ H + t < p0 i ∨
      (nextIndex h ≠ 0 ∧ (h.val (nextIndex h - 1)).2 = .inl i ∧
        H + t < (h.val (nextIndex h - 1)).1 + ρ) := by
  unfold remainingPulse
  rw [NNReal.coe_max, lt_max_iff, Real.coe_toNNReal', lt_max_iff]
  split_ifs with hc
  · rw [Real.coe_toNNReal', lt_max_iff]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl (by linarith)
      · linarith
      · exact Or.inr ⟨hc.1, hc.2, by linarith⟩
      · linarith
    · rintro (h | ⟨_, _, h⟩)
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inr (Or.inl (by linarith))
  · simp only [NNReal.coe_zero]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (by linarith)
      · linarith
      · linarith
    · rintro (h | ⟨h1, h2, _⟩)
      · exact Or.inl (Or.inl (by linarith))
      · exact absurd ⟨h1, h2⟩ hc

/-- The remaining refractory release composes across two cuts. -/
theorem remainingRelease_compose (c Δ ρ : ℝ) (hc : 0 ≤ c) (hΔ : 0 ≤ Δ) (hρ : 0 < ρ)
    (r0 : ℝ≥0) (P F : FiniteActionHistory (Fin N))
    (hP : nextIndex P ≠ 0 → (P.val (nextIndex P - 1)).1 < c)
    (hF : nextIndex F ≠ 0 → 0 ≤ (F.val (nextIndex F - 1)).1) :
    remainingRelease Δ ρ (remainingRelease c ρ r0 P) F =
      remainingRelease (c + Δ) ρ r0 (joinHistory c P F) := by
  have hrelP : release ρ P < c + ρ := by
    unfold release
    split_ifs with h0
    · linarith
    · linarith [hP h0]
  refine nnreal_eq_of_lt_iff fun t ht ↦ ?_
  rw [lt_remainingRelease _ _ _ _ ht, lt_remainingRelease _ _ _ _ ht, lt_max_iff,
    lt_remainingRelease c ρ r0 P (t := Δ + t) (by linarith), release_join, lt_max_iff,
    lt_max_iff]
  by_cases hf : nextIndex F = 0
  · have hz : release ρ F = 0 := by simp only [release, hf, ite_true]
    simp only [hf, ite_true, hz]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · linarith
    · rintro (h | h)
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inl (Or.inr (by linarith))
  · have hrel : release ρ F = (F.val (nextIndex F - 1)).1 + ρ := by
      simp only [release, hf, ite_false]
    have hF0 := hF hf
    simp only [hf, ite_false]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by rw [hrel] at *; linarith)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inr (by linarith)

/-- The live attention pulses compose across two cuts, when the last past
focus and the last future focus are a full pause apart. -/
theorem remainingPulse_compose (c Δ ρ : ℝ) (hΔ : 0 ≤ Δ)
    (p0 : Fin N → ℝ≥0) (P F : FiniteActionHistory (Fin N))
    (hF : nextIndex F ≠ 0 → (F.val (nextIndex F - 1)).1 < Δ)
    (hsep : nextIndex P ≠ 0 → nextIndex F ≠ 0 →
      (P.val (nextIndex P - 1)).1 + ρ ≤ c + (F.val (nextIndex F - 1)).1) :
    remainingPulse Δ ρ (remainingPulse c ρ p0 P) F =
      remainingPulse (c + Δ) ρ p0 (joinHistory c P F) := by
  funext i
  obtain ⟨hn, hlastF, hlastP⟩ := join_last c P F
  refine nnreal_eq_of_lt_iff fun t ht ↦ ?_
  rw [lt_remainingPulse _ _ _ _ _ ht, lt_remainingPulse _ _ _ _ _ ht,
    lt_remainingPulse c ρ p0 P i (t := Δ + t) (by linarith), hn]
  by_cases hf : nextIndex F = 0
  · have hfalse : ¬(nextIndex F ≠ 0) := fun h ↦ h hf
    by_cases hp : nextIndex P = 0
    · have hz : nextIndex P + nextIndex F = 0 := by omega
      simp only [hp, hf, ne_eq, not_true_eq_false, false_and, or_false, add_zero]
      constructor <;> intro h <;> linarith
    · have hs := hlastP hf hp
      have hnz : nextIndex P + nextIndex F ≠ 0 := by omega
      simp only [hfalse, false_and, or_false, hs, hp, hnz, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨h1, by linarith⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨h1, by linarith⟩
  · obtain ⟨j, hj⟩ := last_occupied F hf
    have hs := hlastF hf j hj
    have hFt := hF hf
    have hnz : nextIndex P + nextIndex F ≠ 0 := by omega
    simp only [hs, hnz, ne_eq, not_false_eq_true, true_and, hf, hj]
    constructor
    · rintro ((h | ⟨hp, _, h⟩) | ⟨h1, h2⟩)
      · exact Or.inl (by linarith)
      · have := hsep hp hf
        linarith
      · exact Or.inr ⟨h1, by linarith⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inr ⟨h1, by linarith⟩

end Clocks
section Cut
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

theorem strict_last_before {C : Type*} (c : ℝ) (h : FiniteActionHistory C)
    (hn : nextIndex (actionPast c h) ≠ 0) :
    ((actionPast c h).val (nextIndex (actionPast c h) - 1)).1 < c := by
  obtain ⟨i, hi⟩ := last_occupied _ hn
  rw [strictPast_occupied c h hi]
  exact ((strictPast_slot c h _ i).mp hi).1

theorem strict_before_or_empty {C : Type*} (c : ℝ) (h : FiniteActionHistory C) (k : ℕ) :
    ((actionPast c h).val k).1 < c ∨ (actionPast c h).val k = emptyActionSlot C := by
  by_cases ht : (h.val k).1 < c
  · exact Or.inl (by simp only [actionPast, ht, ite_true])
  · exact Or.inr (by simp only [actionPast, ht, ite_false])

/-- The remaining releases of the continuation cut at a later elapsed time
are the remaining releases of the original run cut at the summed time. -/
theorem cut_release_compose {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (Δ : Ω → ℝ≥0)
    (a : A) (ω : Ω) (c : Bool) :
    cutRelease (cutObserved r hτ) Δ a ω c = cutRelease r (fun ω ↦ τ ω + Δ ω) a ω c := by
  unfold cutRelease
  rw [cut_native_records r hτ (Δ ω) ω a c]
  change remainingRelease (Δ ω) ((r.member a).pause c)
      (remainingRelease (τ ω) ((r.member a).pause c) (r.release a ω c)
        (actionPast (τ ω) (r.records (τ ω) ω a c).val))
      (actionPast (Δ ω) (onsetHistory (τ ω) (r.records (τ ω + Δ ω) ω a c).val)) = _
  rw [strict_records_horizon r (τ ω) (Δ ω) ω a c]
  set h := (r.records (τ ω + Δ ω) ω a c).val with hh
  have hch : ChronologicalHistory h := (r.records (τ ω + Δ ω) ω a c).property
  have hjoin := joinHistory_strict_onset hch (τ ω)
  conv_rhs => rw [← hjoin, NNReal.coe_add, ← joinHistory_past,
    actionPast_join_window _ _ (Δ ω).coe_nonneg _ _ (strict_before_or_empty (τ ω) h)]
  refine remainingRelease_compose _ _ _ (τ ω).coe_nonneg (Δ ω).coe_nonneg
    (r.pause_positive a c) _ _ _ (strict_last_before _ _) fun hn ↦ ?_
  obtain ⟨i, hi⟩ := last_occupied _ hn
  rw [strictPast_occupied _ _ hi]
  exact (strict_onset_valid hch (τ ω)).2.2.1 _ i ((strictPast_slot _ _ _ i).mp hi).2

/-- The live attention pulses of the continuation cut at a later elapsed
time are those of the original run cut at the summed time. -/
theorem cut_pulse_compose {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (Δ : Ω → ℝ≥0)
    (a : A) (ω : Ω) :
    cutPulse (cutObserved r hτ) Δ a ω = cutPulse r (fun ω ↦ τ ω + Δ ω) a ω := by
  unfold cutPulse
  rw [cut_native_records r hτ (Δ ω) ω a true]
  change remainingPulse (Δ ω) ((r.member a).pause true)
      (remainingPulse (τ ω) ((r.member a).pause true) (r.pulseRemaining a ω)
        (actionPast (τ ω) (r.records (τ ω) ω a true).val))
      (actionPast (Δ ω) (onsetHistory (τ ω) (r.records (τ ω + Δ ω) ω a true).val)) = _
  rw [strict_records_horizon r (τ ω) (Δ ω) ω a true]
  let S := r.nativeSchedule (τ ω + Δ ω) ω a true
  set h := (r.records (τ ω + Δ ω) ω a true).val with hh
  have hch : ChronologicalHistory h := (r.records (τ ω + Δ ω) ω a true).property
  have hjoin := joinHistory_strict_onset hch (τ ω)
  conv_rhs => rw [← hjoin, NNReal.coe_add, ← joinHistory_past,
    actionPast_join_window _ _ (Δ ω).coe_nonneg _ _ (strict_before_or_empty (τ ω) h)]
  refine remainingPulse_compose _ _ _ (Δ ω).coe_nonneg _ _ _ (strict_last_before _ _)
    fun hp hf ↦ ?_
  obtain ⟨i, hi⟩ := last_occupied _ hp
  obtain ⟨j, hj⟩ := last_occupied _ hf
  have hi' := ((strictPast_slot _ _ _ i).mp hi).2
  have hj' := ((strictPast_slot _ _ _ j).mp hj).2
  have hsl := (onsetHistory_slot (τ ω) h _ j).mp hj'
  rw [strictPast_occupied _ _ hi, strictPast_occupied _ _ hj, onsetHistory_time _ _ hj']
  have hlt : nextIndex (actionPast (τ ω) h) - 1 <
      nextIndex (actionPast (τ ω) h) + (nextIndex (actionPast (Δ ω)
        (onsetHistory (τ ω) h)) - 1) := by omega
  have hsep : (h.val (nextIndex (actionPast (τ ω) h) - 1)).1 + (r.member a).pause true ≤
      (h.val (nextIndex (actionPast (τ ω) h) + (nextIndex (actionPast (Δ ω)
        (onsetHistory (τ ω) h)) - 1))).1 :=
    native_event_separated S hlt (native_slot_event S hi') (native_slot_event S hsl)
  linarith

end Cut
end
end MindFormal.A759CompleteRestart
