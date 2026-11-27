import MindFormal.Run.NativeHistory
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
set_option linter.style.header false

/-! Compact finite encodings of singleton native records. The extra point
H+1 means absence; it is separated from all actual event times in [0,H]. -/
namespace MindFormal.A617Settling
noncomputable section
open Set Filter Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def ValidTimes (H p : ℝ) {L : ℕ} (e : Fin L → ℝ) : Prop :=
  (∀ k, e k ∈ Icc 0 H ∨ e k = H+1) ∧
  (∀ k m, k < m → e m = H+1 ∨ e k+p ≤ e m)

theorem validTimes_closed (H p : ℝ) (L : ℕ) : IsClosed {e : Fin L → ℝ | ValidTimes H p e} := by
  have ha (k : Fin L) : IsClosed {e : Fin L → ℝ | e k ∈ Icc 0 H ∨ e k = H+1} :=
    (isClosed_Icc.preimage (continuous_apply k)).union
      (isClosed_eq (continuous_apply k) continuous_const)
  have hb (k m : Fin L) : IsClosed {e : Fin L → ℝ | e m = H+1 ∨ e k+p ≤ e m} :=
    (isClosed_eq (continuous_apply m) continuous_const).union
      (isClosed_le ((continuous_apply k).add continuous_const) (continuous_apply m))
  change IsClosed ({e : Fin L → ℝ | ∀ k, e k ∈ Icc 0 H ∨ e k = H+1} ∩
    {e : Fin L → ℝ | ∀ k m, k < m → e m = H+1 ∨ e k+p ≤ e m})
  simpa only [Set.ofPred_forall] using (isClosed_iInter ha).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun m ↦
      isClosed_iInter fun _h : k < m ↦ hb k m)

def timedHistory (H : ℝ) {L : ℕ} (e : Fin L → ℝ) : FiniteActionHistory (Fin 1) :=
  ⟨fun k ↦ if hk : k < L then
    if e ⟨k,hk⟩ ≤ H then (e ⟨k,hk⟩,Sum.inl 0) else emptyActionSlot (Fin 1)
    else emptyActionSlot (Fin 1),
    ⟨L,fun k hk ↦ by simp only [dite_eq_right (not_lt.mpr hk)]⟩⟩

theorem timedHistory_inl (H : ℝ) {L : ℕ} (e : Fin L → ℝ) (k : ℕ) (i : Fin 1) :
    ((timedHistory H e).val k).2 = Sum.inl i ↔ ∃ hk : k < L, e ⟨k,hk⟩ ≤ H := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  by_cases hk : k < L
  · by_cases ht : e ⟨k,hk⟩ ≤ H
    · simp [timedHistory,hk,ht]
    · simp [timedHistory,hk,ht,emptyActionSlot]
  · simp [timedHistory,hk,emptyActionSlot]

theorem timedHistory_present (H : ℝ) {L : ℕ} (e : Fin L → ℝ)
    (k : Fin L) (hk : e k ≤ H) :
    (timedHistory H e).val k = (e k,Sum.inl 0) := by
  simp only [timedHistory,dite_eq_left k.isLt,ite_eq_left hk]

theorem timedHistory_chronological {H p : ℝ} {L : ℕ} (hp : 0 < p)
    (e : Fin L → ℝ) (he : ValidTimes H p e) : ChronologicalHistory (timedHistory H e) := by
  have htime (k : Fin L) (hk : e k ≤ H) : e k ∈ Icc 0 H := by
    rcases he.1 k with h | h
    · exact h
    · linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro k i hk
    obtain ⟨hkl,ht⟩ := (timedHistory_inl H e k i).mp hk
    rw [timedHistory_present H e ⟨k,hkl⟩ ht]
    exact (htime ⟨k,hkl⟩ ht).1
  · intro k m i j hkm hk hm
    obtain ⟨hkl,hkt⟩ := (timedHistory_inl H e k i).mp hk
    obtain ⟨hml,hmt⟩ := (timedHistory_inl H e m j).mp hm
    rw [timedHistory_present H e ⟨k,hkl⟩ hkt,timedHistory_present H e ⟨m,hml⟩ hmt]
    rcases he.2 ⟨k,hkl⟩ ⟨m,hml⟩ hkm with h | h
    · linarith
    · linarith
  · intro k m j hkm hm
    obtain ⟨hml,hmt⟩ := (timedHistory_inl H e m j).mp hm
    have hkl : k < L := hkm.trans hml
    have hkt : e ⟨k,hkl⟩ ≤ H := by
      rcases he.2 ⟨k,hkl⟩ ⟨m,hml⟩ hkm with h | h
      · linarith
      · linarith
    exact ⟨0,(timedHistory_inl H e k 0).mpr ⟨hkl,hkt⟩⟩
  · intro k hk
    simp only [timedHistory] at hk ⊢
    split_ifs at hk ⊢ <;> simp_all [emptyActionSlot]

def nativeTimes {g v : ℝ → Fin 1 → ℝ} {H p : ℝ}
    (S : NativeSchedule g v H p) (L : ℕ) (k : Fin L) : ℝ :=
  match (S.search k).event with
  | none => H+1
  | some z => z.1

theorem nativeTimes_valid {g v : ℝ → Fin 1 → ℝ} {H p : ℝ}
    (S : NativeSchedule g v H p) (L : ℕ) : ValidTimes H p (nativeTimes S L) := by
  constructor
  · intro k
    cases hk : (S.search k).event with
    | none => exact Or.inr (by simp only [nativeTimes,hk])
    | some z =>
      left
      simp only [nativeTimes,hk]
      exact ⟨(mul_nonneg (Nat.cast_nonneg k.val) S.positive_pause.le).trans
        (native_event_time_lower S k z.1 z.2 hk),(S.search k).attained _ _ hk |>.2.1⟩
  · intro k m hkm
    cases hm : (S.search m).event with
    | none => exact Or.inl (by simp only [nativeTimes,hm])
    | some z =>
      right
      cases hk : (S.search k).event with
      | none => exact False.elim (by
          have hn := native_terminal_after S k m (Nat.le_of_lt hkm) hk
          rw [hm] at hn
          contradiction)
      | some y =>
        simp only [nativeTimes,hk,hm]
        exact native_event_separated S hkm hk hm

theorem nativeTimes_history {g v : ℝ → Fin 1 → ℝ} {H p : ℝ}
    (S : NativeSchedule g v H p) (L : ℕ) (hL : H < (L : ℝ) * p) :
    timedHistory H (nativeTimes S L) = nativeActionHistory S := by
  apply Subtype.ext
  funext k
  by_cases hk : k < L
  · cases hs : (S.search k).event with
    | none => simp [timedHistory,hk,nativeTimes,hs,nativeActionHistory]
    | some z =>
      have ht := (S.search k).attained _ _ hs |>.2.1
      have hz : z.2 = 0 := Subsingleton.elim _ _
      simp [timedHistory,hk,nativeTimes,hs,nativeActionHistory,ht,hz]
  · have hs : (S.search k).event = none := by
      cases he : (S.search k).event with
      | none => rfl
      | some z =>
        have hl := native_event_time_lower S k z.1 z.2 he
        have ht := (S.search k).attained _ _ he |>.2.1
        have hkl : (L : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt hk
        have hh := mul_le_mul_of_nonneg_right hkl S.positive_pause.le
        linarith
    simp [timedHistory,hk,nativeActionHistory,hs]

end
end MindFormal.A617Settling
