import MindFormal.Run.A617Settling.TimedCodes
import MindFormal.Run.GroupReplayClocks
import Mathlib.Topology.Sequences
set_option linter.style.header false

/-! Subsequences of finite native time codes and stable strict-past
bit counts away from their finitely many limiting event times. -/
namespace MindFormal.A617Settling
noncomputable section
open Set Filter Topology RetainedClock
attribute [local instance] Classical.decEq Classical.propDecidable

theorem validTimes_compact {H : ℝ} (hH : 0 ≤ H) (p : ℝ) (L : ℕ) :
    IsCompact {e : Fin L → ℝ | ValidTimes H p e} := by
  apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin L ↦ (0 : ℝ))
    (fun _ ↦ H+1))).of_isClosed_subset (validTimes_closed H p L)
  intro e he
  constructor <;> intro k
  · rcases he.1 k with hk | hk
    · exact hk.1
    · rw [hk]; positivity
  · rcases he.1 k with hk | hk
    · linarith [hk.2]
    · exact hk.le

theorem validTimes_subseq {K : Type*} [Finite K] {H : ℝ} (hH : 0 ≤ H)
    (p : K → ℝ) (L : ℕ) (e : ℕ → K → Fin L → ℝ)
    (he : ∀ n c, ValidTimes H (p c) (e n c)) :
    ∃ z : K → Fin L → ℝ, (∀ c, ValidTimes H (p c) (z c)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (e ∘ φ) atTop (𝓝 z) := by
  let := Fintype.ofFinite K
  have hc : IsCompact {z : K → Fin L → ℝ | ∀ c, ValidTimes H (p c) (z c)} := by
    simpa only [Set.ofPred_forall,Set.mem_ofPred_eq] using
      isCompact_pi_infinite (fun c ↦ validTimes_compact hH (p c) L)
  exact hc.tendsto_subseq he

theorem nextIndex_eq_of_labels (h k : FiniteActionHistory (Fin 1))
    (he : ∀ j, (h.val j).2 = (k.val j).2) : nextIndex h = nextIndex k := by
  let : DecidableEq (Fin 1) := fun a b ↦ Classical.propDecidable (a = b)
  unfold nextIndex
  exact Nat.find_congr' (fun {j} ↦ by rw [he j])

theorem timedHistory_past_label {H : ℝ} {L : ℕ} (e : Fin L → ℝ)
    (t : ℝ) (ht : t ≤ H) (k : Fin L) :
    (((actionPast t (timedHistory H e)).val k).2) =
      if e k < t then Sum.inl 0 else Sum.inr () := by
  by_cases hkt : e k < t
  · have hkH : e k ≤ H := hkt.le.trans ht
    simp [actionPast,timedHistory,k.isLt,hkH,hkt]
  · by_cases hkH : e k ≤ H
    · simp [actionPast,timedHistory,k.isLt,hkH,hkt,emptyActionSlot]
    · simp [actionPast,timedHistory,k.isLt,hkH,hkt,emptyActionSlot]

theorem timedHistory_past_eventually {H : ℝ} {L : ℕ}
    (e : ℕ → Fin L → ℝ) (z : Fin L → ℝ) (he : Tendsto e atTop (𝓝 z))
    (t : ℝ) (ht : t ≤ H) (hne : ∀ k, z k ≠ t) :
    ∀ᶠ n in atTop, nextIndex (actionPast t (timedHistory H (e n))) =
      nextIndex (actionPast t (timedHistory H z)) := by
  have hcomp (k : Fin L) : ∀ᶠ n in atTop, (e n k < t ↔ z k < t) := by
    have hk := (continuous_apply k).tendsto z |>.comp he
    rcases lt_or_gt_of_ne (hne k) with hlt | hgt
    · filter_upwards [hk.eventually (gt_mem_nhds hlt)] with n hn
      exact iff_of_true hn hlt
    · filter_upwards [hk.eventually (lt_mem_nhds hgt)] with n hn
      exact iff_of_false (not_lt.mpr hn.le) (not_lt.mpr hgt.le)
  filter_upwards [Filter.eventually_all.mpr hcomp] with n hn
  apply nextIndex_eq_of_labels
  intro j
  by_cases hj : j < L
  · rw [timedHistory_past_label (e n) t ht ⟨j,hj⟩,
      timedHistory_past_label z t ht ⟨j,hj⟩]
    simp only [hn ⟨j,hj⟩]
  · simp [actionPast,timedHistory,hj,emptyActionSlot]

theorem timedHistory_past_eq_of_early_agree {H t : ℝ} {L : ℕ}
    (e z : Fin L → ℝ) (he : ∀ k, min (e k) (z k) < t → e k = z k) :
    actionPast t (timedHistory H e) = actionPast t (timedHistory H z) := by
  apply Subtype.ext
  funext j
  by_cases hj : j < L
  · let k : Fin L := ⟨j,hj⟩
    by_cases hk : min (e k) (z k) < t
    · have heq := he k hk
      simp only [actionPast,timedHistory,dite_eq_left hj]
      change (if ((if e k ≤ H then (e k,Sum.inl (0 : Fin 1)) else emptyActionSlot _)).1 < t
          then (if e k ≤ H then (e k,Sum.inl 0) else emptyActionSlot _) else emptyActionSlot _) =
        (if ((if z k ≤ H then (z k,Sum.inl (0 : Fin 1)) else emptyActionSlot _)).1 < t
          then (if z k ≤ H then (z k,Sum.inl 0) else emptyActionSlot _) else emptyActionSlot _)
      rw [heq]
    · have he' : ¬ e k < t := not_lt.mpr ((le_min_iff.mp (not_lt.mp hk)).1)
      have hz' : ¬ z k < t := not_lt.mpr ((le_min_iff.mp (not_lt.mp hk)).2)
      by_cases heH : e k ≤ H <;> by_cases hzH : z k ≤ H <;>
        simp [actionPast,timedHistory,hj,show e ⟨j,hj⟩ = e k from rfl,
          show z ⟨j,hj⟩ = z k from rfl,heH,hzH,he',hz',emptyActionSlot]
  · simp [actionPast,timedHistory,hj,emptyActionSlot]

end
end MindFormal.A617Settling
