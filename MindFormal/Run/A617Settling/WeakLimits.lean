import MindFormal.Run.A617Settling.WeakNative
set_option linter.style.header false

/-! Closed inequalities obeyed by limits of the actual native records.
The lower qualification boundary is kept strict only after the release. -/
namespace MindFormal.A617Settling
noncomputable section
open Set Filter Topology
attribute [local instance] Classical.propDecidable

theorem codeRelease_tendsto {L : ℕ} {p : ℝ} (e : ℕ → Fin L → ℝ) (z : Fin L → ℝ)
    (he : Tendsto e atTop (𝓝 z)) (enter : ℕ → ℝ) (v : ℝ)
    (hv : Tendsto enter atTop (𝓝 v)) (k : Fin L) :
    Tendsto (fun n ↦ codeRelease (enter n) p (e n) k) atTop (𝓝 (codeRelease v p z k)) := by
  by_cases hk : k.val = 0
  · simpa only [codeRelease,dite_eq_left hk] using hv
  · simpa only [codeRelease,dite_eq_right hk,Function.comp_def] using
      hv.max (((continuous_apply (⟨k.val-1,by omega⟩ : Fin L)).tendsto z |>.comp he).add_const p)

theorem validTimes_eventually_present {H p : ℝ} {L : ℕ}
    (e : ℕ → Fin L → ℝ) (z : Fin L → ℝ) (he : Tendsto e atTop (𝓝 z))
    (hv : ∀ n, ValidTimes H p (e n)) (k : Fin L) (hk : z k ≤ H) :
    ∀ᶠ n in atTop, e n k ≤ H := by
  have ht : z k < H+1 := by linarith
  filter_upwards [((continuous_apply k).tendsto z |>.comp he).eventually (gt_mem_nhds ht)]
    with n hn
  rcases (hv n).1 k with h | h
  · exact h.2
  · change e n k < H+1 at hn
    linarith

theorem strict_times_weak_limit {H p : ℝ} {L : ℕ}
    (e : ℕ → Fin L → ℝ) (z : Fin L → ℝ) (he : Tendsto e atTop (𝓝 z))
    (enter : ℕ → ℝ) (v : ℝ) (hv : Tendsto enter atTop (𝓝 v)) (hv0 : 0 ≤ v)
    (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hs : ∀ n, StrictNativeTimes H (enter n) p (e n) (g n))
    (hf : ∀ t ∈ Icc 0 H, Tendsto (fun n ↦ g n t) atTop (𝓝 (f t)))
    (hhit : ∀ k, z k ≤ H → Tendsto (fun n ↦ g n (e n k)) atTop (𝓝 (f (z k)))) :
    WeakNativeTimes H v p z f := by
  have hz : ValidTimes H p z := (validTimes_closed H p L).mem_of_tendsto he
    (Filter.Eventually.of_forall fun n ↦ (hs n).1)
  refine ⟨hz,?_,?_⟩
  · intro k hk
    have hpresent := validTimes_eventually_present e z he (fun n ↦ (hs n).1) k hk
    constructor
    · apply le_of_tendsto_of_tendsto (codeRelease_tendsto e z he enter v hv k)
        ((continuous_apply k).tendsto z |>.comp he)
      filter_upwards [hpresent] with n hn
      exact (hs n).2.1 k hn |>.1
    · apply ge_of_tendsto (hhit k hk)
      filter_upwards [hpresent] with n hn
      exact (hs n).2.1 k hn |>.2
  · intro k t hrel htk htH
    have ht0 : 0 ≤ t := by
      have hr : v ≤ codeRelease v p z k := by
        unfold codeRelease
        split_ifs
        · exact le_rfl
        · exact le_max_left _ _
      exact (hv0.trans hr).trans hrel.le
    have hr := (codeRelease_tendsto e z he enter v hv k).eventually (gt_mem_nhds hrel)
    have ht := ((continuous_apply k).tendsto z |>.comp he).eventually (lt_mem_nhds htk)
    apply le_of_tendsto (hf t ⟨ht0,htH⟩)
    filter_upwards [hr,ht] with n hn hm
    exact ((hs n).2.2 k t hn.le hm htH).le

end
end MindFormal.A617Settling
