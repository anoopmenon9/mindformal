import MindFormal.Run.A617Settling.RetainedContinuity
import MindFormal.Run.A617Settling.TimedPulse
set_option linter.style.header false

/-! At an observation away from an event, the actual finite mark pattern
stabilizes and every retained event time converges. -/
namespace MindFormal.A617Settling
noncomputable section
open Set Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem timedHistory_labels_eventually {L : ℕ} (e : ℕ → Fin L → ℝ) (z : Fin L → ℝ)
    (he : Tendsto e atTop (𝓝 z)) (T : ℝ) (hne : ∀ k, z k ≠ T) :
    ∀ᶠ n in atTop, ∀ j, ((timedHistory T (e n)).val j).2 = ((timedHistory T z).val j).2 := by
  have hk k := real_comparisons_eventually ((continuous_apply k).tendsto z |>.comp he) (hne k)
  filter_upwards [Filter.eventually_all.mpr hk] with n hn j
  by_cases hj : j < L
  · let k : Fin L := ⟨j,hj⟩
    by_cases hz : z k ≤ T
    · have hnk : e n k ≤ T := (hn k).1.mpr hz
      rw [timedHistory_present T (e n) k hnk,timedHistory_present T z k hz]
    · have hnk : ¬ e n k ≤ T := fun h ↦ hz ((hn k).1.mp h)
      simp only [timedHistory,dite_eq_left hj,show (⟨j,hj⟩ : Fin L) = k from rfl,
        ite_eq_right hz,ite_eq_right hnk]
  · simp only [timedHistory,dite_eq_right hj]

theorem timedHistory_times_tendsto {L : ℕ} (e : ℕ → Fin L → ℝ) (z : Fin L → ℝ)
    (he : Tendsto e atTop (𝓝 z)) (T : ℝ) (hne : ∀ k, z k ≠ T) (j : ℕ) :
    Tendsto (fun n ↦ ((timedHistory T (e n)).val j).1) atTop
      (𝓝 ((timedHistory T z).val j).1) := by
  by_cases hj : j < L
  · let k : Fin L := ⟨j,hj⟩
    have hk := real_comparisons_eventually ((continuous_apply k).tendsto z |>.comp he) (hne k)
    by_cases hz : z k ≤ T
    · have htime : ((timedHistory T z).val j).1 = z k :=
        congrArg Prod.fst (timedHistory_present T z k hz)
      rw [htime]
      apply ((continuous_apply k).tendsto z |>.comp he).congr'
      filter_upwards [hk] with n hn
      exact (congrArg Prod.fst (timedHistory_present T (e n) k (hn.1.mpr hz))).symm
    · have htime : ((timedHistory T z).val j).1 = 0 := by
        simp only [timedHistory,dite_eq_left hj,show (⟨j,hj⟩ : Fin L) = k from rfl,
          ite_eq_right hz,emptyActionSlot]
      rw [htime]
      apply tendsto_const_nhds.congr'
      filter_upwards [hk] with n hn
      have hnk : ¬ e n k ≤ T := fun h ↦ hz (hn.1.mp h)
      simp only [timedHistory,dite_eq_left hj,show (⟨j,hj⟩ : Fin L) = k from rfl,
        ite_eq_right hnk,emptyActionSlot]
  · simpa only [timedHistory,dite_eq_right hj,emptyActionSlot] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

theorem timedHistory_censor {H : ℝ} {T : ℝ≥0} (hT : (T : ℝ) ≤ H)
    {L : ℕ} (e : Fin L → ℝ) :
    censorHistory T (timedHistory H e) = timedHistory T e := by
  apply Subtype.ext
  funext j
  rw [censorHistory_val]
  by_cases hj : j < L
  · let k : Fin L := ⟨j, hj⟩
    by_cases hH : e k ≤ H
    · rw [timedHistory_present H e k hH]
      have hi : slotTime ((e k, Sum.inl (0 : Fin 1)) : ActionSlot (Fin 1)) ≤
          (T : WithTop NNReal) ↔ e k ≤ (T : ℝ) := by
        rw [slotTime, WithTop.coe_le_coe]
        exact Real.toNNReal_le_iff_le_coe
      simp only [hi, timedHistory, dite_eq_left hj, k]
    · have ht : ¬ e k ≤ (T : ℝ) := fun h ↦ hH (h.trans hT)
      have hH' : (timedHistory H e).val j = emptyActionSlot (Fin 1) := by
        simp only [timedHistory, dite_eq_left hj]
        exact ite_eq_right hH
      have ht' : (timedHistory T e).val j = emptyActionSlot (Fin 1) := by
        simp only [timedHistory, dite_eq_left hj]
        exact ite_eq_right ht
      rw [hH', ht']
      split_ifs <;> rfl
  · simp only [timedHistory, dite_eq_right hj]
    split_ifs <;> rfl

theorem timedHistory_eq_of_prefix_agree {H T : ℝ} {L : ℕ} (hT : T < H)
    (e z : Fin L → ℝ) (he : ∀ k, min (e k) (z k) < H → e k = z k) :
    timedHistory T e = timedHistory T z := by
  apply Subtype.ext
  funext j
  by_cases hj : j < L
  · let k : Fin L := ⟨j, hj⟩
    by_cases hk : min (e k) (z k) < H
    · have h := he k hk
      simp only [timedHistory, dite_eq_left hj]
      change (if e k ≤ T then (e k, Sum.inl (0 : Fin 1)) else emptyActionSlot _) =
        (if z k ≤ T then (z k, Sum.inl (0 : Fin 1)) else emptyActionSlot _)
      rw [h]
    · have heT : ¬ e k ≤ T := fun h ↦ hk (((min_le_left (e k) (z k)).trans h).trans_lt hT)
      have hzT : ¬ z k ≤ T := fun h ↦ hk (((min_le_right (e k) (z k)).trans h).trans_lt hT)
      simp only [timedHistory, dite_eq_left hj]
      change (if e k ≤ T then (e k, Sum.inl (0 : Fin 1)) else emptyActionSlot _) =
        (if z k ≤ T then (z k, Sum.inl (0 : Fin 1)) else emptyActionSlot _)
      simp only [ite_eq_right heT, ite_eq_right hzT]
  · simp only [timedHistory, dite_eq_right hj]

theorem codes_avoid_of_prefix_agree {H T : ℝ} {L : ℕ} (hT : T < H)
    (e z : Fin L → ℝ) (he : ∀ k, min (e k) (z k) < H → e k = z k)
    (hz : ∀ k, z k ≠ T) : ∀ k, e k ≠ T := by
  intro k hk
  have heq := he k ((min_le_left _ _).trans_lt (hk ▸ hT))
  exact hz k (heq.symm.trans hk)

end
end MindFormal.A617Settling
