import MindFormal.Run.A617Settling.WeakNative
import MindFormal.Run.ResidualNative
set_option linter.style.header false

/-! The weak-limit constraints are derived from the actual release-gated
native schedule, including the first event at a zero remaining release. -/
namespace MindFormal.A617Settling
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem native_code_release {g v : ℝ → Fin 1 → ℝ}
    {H p : ℝ} (enter : ℝ≥0)
    (S : NativeSchedule g v H p)
    {L : ℕ} (k : Fin L)
    (ha : nativeTimes S L k ≤ H ∨ codeRelease enter p (nativeTimes S L) k ≤ H) :
    codeRelease enter p (nativeTimes S L) k = max (enter : ℝ) (S.release k) := by
  by_cases hk : k.val = 0
  · simp only [codeRelease,dite_eq_left hk]
    rw [hk,S.initial_release,max_eq_left enter.coe_nonneg]
  · let j : Fin L := ⟨k.val-1,by omega⟩
    have hj : j.val+1 = k.val := by dsimp [j]; omega
    cases he : (S.search j).event with
    | none =>
      have hnone : (S.search k).event = none :=
        native_terminal_after S j k (by change k.val-1 ≤ k.val; omega) he
      have hab : H+1 ≤ codeRelease enter p (nativeTimes S L) k := by
        simp only [codeRelease,dite_eq_right hk]
        change H+1 ≤ max (enter : ℝ) (nativeTimes S L j+p)
        rw [nativeTimes,he]
        exact (le_add_of_nonneg_right S.positive_pause.le).trans (le_max_right _ _)
      rcases ha with ha | ha
      · simp only [nativeTimes,hnone] at ha
        linarith
      · linarith
    | some z =>
      have hr := S.next_release j z.1 z.2 he
      rw [hj] at hr
      simp only [codeRelease,dite_eq_right hk]
      change max (enter : ℝ) (nativeTimes S L j+p) = max (enter : ℝ) (S.release k)
      rw [nativeTimes,he,hr]

theorem nativeTimes_strict {g : ℝ → ℝ} {v : ℝ → Fin 1 → ℝ}
    {H p : ℝ} (enter : ℝ≥0)
    (S : NativeSchedule (residualGuard enter (fun t _ ↦ g t)) v H p) (L : ℕ) :
    StrictNativeTimes H enter p (nativeTimes S L) g := by
  refine ⟨nativeTimes_valid S L,?_,?_⟩
  · intro k hk
    cases he : (S.search k).event with
    | none => simp only [nativeTimes,he] at hk; linarith
    | some z =>
      have ha := (S.search k).attained z.1 z.2 he
      have hg := (residualGuard_qualifies enter _ z.1 z.2).mp ha.2.2
      rw [native_code_release enter S k (Or.inl hk)]
      simp only [nativeTimes,he]
      exact ⟨max_le hg.1 ha.1,hg.2⟩
  · intro k t hrel htk htH
    have hr := native_code_release enter S k (Or.inr (hrel.trans htH))
    rw [hr] at hrel
    have hent : (enter : ℝ) ≤ t := (le_max_left _ _).trans hrel
    have hsrel : S.release k ≤ t := (le_max_right _ _).trans hrel
    have hg : residualGuard enter (fun (t : ℝ) (_ : Fin 1) ↦ g t) t 0 < 0 := by
      cases he : (S.search k).event with
      | none => exact (S.search k).deferred he t ⟨hsrel,htH⟩ 0
      | some z =>
        simp only [nativeTimes,he] at htk
        exact (S.search k).earliest z.1 z.2 he t hsrel htk 0
    by_contra hn
    exact (not_lt_of_ge ((residualGuard_qualifies enter _ t 0).mpr
      ⟨hent,not_lt.mp hn⟩)) hg

theorem nativeTimes_strict_of_qualifies {g v : ℝ → Fin 1 → ℝ} {H p : ℝ}
    (enter : ℝ≥0) (S : NativeSchedule g v H p) (L : ℕ) (f : ℝ → ℝ)
    (hqual : ∀ t ∈ Icc 0 H, ∀ i, 0 ≤ g t i ↔ (enter : ℝ) ≤ t ∧ 0 ≤ f t) :
    StrictNativeTimes H enter p (nativeTimes S L) f := by
  refine ⟨nativeTimes_valid S L,?_,?_⟩
  · intro k hk
    cases he : (S.search k).event with
    | none => simp only [nativeTimes,he] at hk; linarith
    | some z =>
      have ha := (S.search k).attained z.1 z.2 he
      have h0 : 0 ≤ z.1 := (mul_nonneg (Nat.cast_nonneg k.val)
        S.positive_pause.le).trans (native_event_time_lower S k z.1 z.2 he)
      have hg := (hqual z.1 ⟨h0,ha.2.1⟩ z.2).mp ha.2.2
      rw [native_code_release enter S k (Or.inl hk)]
      simp only [nativeTimes,he]
      exact ⟨max_le hg.1 ha.1,hg.2⟩
  · intro k t hrel htk htH
    have hr := native_code_release enter S k (Or.inr (hrel.trans htH))
    rw [hr] at hrel
    have hent : (enter : ℝ) ≤ t := (le_max_left _ _).trans hrel
    have hsrel : S.release k ≤ t := (le_max_right _ _).trans hrel
    have hg : g t 0 < 0 := by
      cases he : (S.search k).event with
      | none => exact (S.search k).deferred he t ⟨hsrel,htH⟩ 0
      | some z =>
        simp only [nativeTimes,he] at htk
        exact (S.search k).earliest z.1 z.2 he t hsrel htk 0
    by_contra hn
    exact (not_lt_of_ge ((hqual t ⟨enter.coe_nonneg.trans hent,htH⟩ 0).mpr
      ⟨hent,not_lt.mp hn⟩)) hg

end
end MindFormal.A617Settling
