import MindFormal.Run.A617Settling.TimedLimits
set_option linter.style.header false

/-! Identification of weak record limits by causality and the original
noise cone at the true native hits. Endpoint events may remain undecided;
every strict prefix is uniquely identified. -/
namespace MindFormal.A617Settling
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

def codeRelease (enter p : ℝ) {L : ℕ} (e : Fin L → ℝ) (k : Fin L) : ℝ :=
  if hk : k.val = 0 then enter else
    max enter (e ⟨k.val-1,by omega⟩+p)

def WeakNativeTimes (H enter p : ℝ) {L : ℕ} (e : Fin L → ℝ) (g : ℝ → ℝ) : Prop :=
  ValidTimes H p e ∧
  (∀ k, e k ≤ H → codeRelease enter p e k ≤ e k ∧ 0 ≤ g (e k)) ∧
  (∀ k t, codeRelease enter p e k < t → t < e k → t ≤ H → g t ≤ 0)

def StrictNativeTimes (H enter p : ℝ) {L : ℕ} (e : Fin L → ℝ) (g : ℝ → ℝ) : Prop :=
  ValidTimes H p e ∧
  (∀ k, e k ≤ H → codeRelease enter p e k ≤ e k ∧ 0 ≤ g (e k)) ∧
  (∀ k t, codeRelease enter p e k ≤ t → t < e k → t ≤ H → g t < 0)

theorem codeRelease_eq_of_early_agree {H p enter h : ℝ} {L : ℕ}
    (hp : 0 < p) (e z : Fin L → ℝ) (he : ValidTimes H p e)
    (hb : ∀ j, min (e j) (z j) < h → e j = z j)
    (k : Fin L) (hk : e k = h) (hh : h < H) :
    codeRelease enter p e k = codeRelease enter p z k := by
  by_cases hz : k.val = 0
  · simp only [codeRelease,dite_eq_left hz]
  · let j : Fin L := ⟨k.val-1,by omega⟩
    have hjk : j < k := by change k.val-1 < k.val; omega
    have hj : e j < h := by
      rcases he.2 j k hjk with h | h
      · rw [hk] at h
        linarith
      · rw [hk] at h
        linarith
    have heq := hb j ((min_le_left _ _).trans_lt hj)
    simp only [codeRelease,dite_eq_right hz]
    change max enter (e j+p) = max enter (z j+p)
    rw [heq]

set_option maxHeartbeats 800000 in
-- The finite earliest-disagreement proof expands both families of native constraints.
theorem weakNative_strict_prefix_unique {K : Type*} [Finite K] {L : ℕ}
    {H : ℝ} (hH : 0 ≤ H) (p enter : K → ℝ) (hp : ∀ c, 0 < p c)
    (e z : K → Fin L → ℝ) (g f : K → ℝ → ℝ)
    (he : ∀ c, WeakNativeTimes H (enter c) (p c) (e c) (g c))
    (hz : ∀ c, StrictNativeTimes H (enter c) (p c) (z c) (f c))
    (hc : ∀ a ∈ Icc 0 H,
      (∀ c, actionPast a (timedHistory H (e c)) = actionPast a (timedHistory H (z c))) →
      ∀ c, g c a = f c a)
    (hx : ∀ c k, z c k < H → ∀ δ : ℝ, 0 < δ → ∃ t : ℝ,
      z c k < t ∧ t < z c k+δ ∧ t ≤ H ∧ g c (z c k) < g c t) :
    ∀ c k, min (e c k) (z c k) < H → e c k = z c k := by
  let := Fintype.ofFinite K
  by_contra hn
  push Not at hn
  obtain ⟨c₀,k₀,h₀,hn₀⟩ := hn
  let s : Finset (K × Fin L) := Finset.univ.filter
    (fun a ↦ e a.1 a.2 ≠ z a.1 a.2 ∧ min (e a.1 a.2) (z a.1 a.2) < H)
  have hs : s.Nonempty := ⟨(c₀,k₀),by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hn₀,h₀⟩⟩
  obtain ⟨a,ha,hm⟩ := s.exists_min_image (fun a ↦ min (e a.1 a.2) (z a.1 a.2)) hs
  have ha' := (Finset.mem_filter.mp ha).2
  let h := min (e a.1 a.2) (z a.1 a.2)
  have hh : h < H := ha'.2
  have hbefore (b : K × Fin L) (hb : min (e b.1 b.2) (z b.1 b.2) < h) :
      e b.1 b.2 = z b.1 b.2 := by
    by_contra hb'
    have hbs : b ∈ s := by
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨hb',hb.trans hh⟩
    exact (not_lt.mpr (hm b hbs)) hb
  have h0 : 0 ≤ h := by
    apply le_min
    · rcases (he a.1).1.1 a.2 with h | h
      · exact h.1
      · rw [h]; positivity
    · rcases (hz a.1).1.1 a.2 with h | h
      · exact h.1
      · rw [h]; positivity
  have hg : g a.1 h = f a.1 h := hc h ⟨h0,hh.le⟩ (fun c ↦
    timedHistory_past_eq_of_early_agree (e c) (z c) (fun j hj ↦ hbefore (c,j) hj)) a.1
  rcases lt_or_gt_of_ne ha'.1 with hez | hze
  · have hek : e a.1 a.2 = h := (min_eq_left hez.le).symm
    have hzk : h < z a.1 a.2 := by simpa only [← hek] using hez
    have hrel := codeRelease_eq_of_early_agree (enter := enter a.1)
      (hp a.1) (e a.1) (z a.1) (he a.1).1
      (fun j hj ↦ hbefore (a.1,j) hj) a.2 hek hh
    have hq := (he a.1).2.1 a.2 (hek ▸ hh.le)
    rw [hek] at hq
    have hr : codeRelease (enter a.1) (p a.1) (z a.1) a.2 ≤ h := by
      rw [← hrel]
      exact hq.1
    have hn := (hz a.1).2.2 a.2 h hr hzk hh.le
    linarith only [hq.2,hg,hn]
  · have hzk : z a.1 a.2 = h := (min_eq_right hze.le).symm
    have hek : h < e a.1 a.2 := by simpa only [← hzk] using hze
    have hrel := codeRelease_eq_of_early_agree (enter := enter a.1)
      (hp a.1) (z a.1) (e a.1) (hz a.1).1
      (fun j hj ↦ (hbefore (a.1,j) (by simpa only [min_comm] using hj)).symm) a.2 hzk hh
    have hq := (hz a.1).2.1 a.2 (hzk ▸ hh.le)
    rw [hzk] at hq
    have hr : codeRelease (enter a.1) (p a.1) (e a.1) a.2 ≤ h := by
      rw [← hrel]
      exact hq.1
    obtain ⟨t,ht0,ht1,htH,hgt⟩ := hx a.1 a.2 (hzk ▸ hh)
      (e a.1 a.2-h) (sub_pos.mpr hek)
    rw [hzk] at ht0 ht1 hgt
    have hte : t < e a.1 a.2 := by linarith only [ht1]
    have hn := (he a.1).2.2 a.2 t (hr.trans_lt ht0) hte htH
    linarith only [hg,hq.2,hgt,hn]

end
end MindFormal.A617Settling
