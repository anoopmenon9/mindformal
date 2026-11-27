import MindFormal.Run.PendingRead
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set
open scoped NNReal

/-- Negativity is needed only until the original next act. Attainment
would contradict that margin, so the whole native slot is deferred. -/
theorem NativeSearch.pending_deferral {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {r H : ℝ} (S : NativeSearch g f r H)
    (hnegative : ∀ t ∈ Icc r H,
      (∀ s i,S.event=some (s,i) → t ≤ s) → ∀ i,g t i < 0) :
    S.event=none := by
  cases he : S.event with
  | none => rfl
  | some q =>
    have hat := S.attained q.1 q.2 he
    have hp : ∀ s i,S.event=some (s,i) → q.1 ≤ s := by
      intro s i hs
      exact le_of_eq (congrArg Prod.fst (Option.some.inj (he.symm.trans hs)))
    exact False.elim ((not_lt_of_ge hat.2.2) (hnegative q.1 ⟨hat.1,hat.2.1⟩ hp q.2))

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Full moving reference margins exclude every native act throughout a
terminal aperture. The comparison stops at the next act; no post-act
input envelope or endpoint-only timeout assertion is required. -/
theorem PhysicalGlobalData.pending_deferral (G : PhysicalGlobalData N n T Λ) (endTime p H : ℝ≥0) (k : ℕ)
    {dr : MindDriftData (Fin N) n T Λ} (R : LearningReference dr H)
    {e room Lg : ℝ} (hLg : 0 ≤ Lg)
    (hrelease : (p : ℝ) ≤ (G.native endTime false).release k)
    (hend : (endTime : ℝ) ≤ p+H)
    (hcompare : ∀ t : HorizonTime (H : ℝ),
      (((p : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ G.hitTime false k →
      ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ e ∧ ‖G.state ((p : ℝ)+t)-R.path t‖ < room)
    (hguard : ∀ t : HorizonTime (H : ℝ),∀ z : PhysicalState N n T Λ,
      ‖z.val-R.path t‖ ≤ room → ∀ i,
      |G.reads.guards false z i-G.reads.guards false (R.realPath t) i| ≤ Lg*‖z.val-R.path t‖)
    (hnegative : ∀ t : HorizonTime (H : ℝ),
      (G.native endTime false).release k ≤ (p : ℝ)+t → (p : ℝ)+t ≤ endTime →
      ∀ i,G.reads.guards false (R.realPath t) i < -(Lg*e)) :
    ((G.native endTime false).search k).event=none := by
  apply NativeSearch.pending_deferral
  intro t ht hp i
  let v : HorizonTime (H : ℝ) := ⟨t-p,by linarith [ht.1],by linarith [ht.2]⟩
  have hv : (p : ℝ)+v=t := by dsimp [v]; ring
  have hc := hcompare v (by rw [hv]; exact G.pending_time_le endTime false k t ht.2 hp)
  rw [hv] at hc
  have hg := (hguard v (G.realPath t) hc.2.le i).trans
    (mul_le_mul_of_nonneg_left hc.1 hLg)
  have hn := hnegative v (by rw [hv]; exact ht.1) (by rw [hv]; exact ht.2) i
  change G.reads.guards false (G.realPath t) i < 0
  linarith [(abs_le.mp hg).2]

/-- Every act in the pending slot is strictly after the actual relative
cutoff. This proves timeout exclusion over the entire aperture, while
allowing the original experiment and its stream to continue afterwards. -/
theorem PhysicalGlobalData.pending_after (G : PhysicalGlobalData N n T Λ)
    (endTime p H : ℝ≥0) (k : ℕ)
    {dr : MindDriftData (Fin N) n T Λ} (R : LearningReference dr H)
    {e room Lg : ℝ} (hLg : 0 ≤ Lg)
    (hrelease : (p : ℝ) ≤ (G.native endTime false).release k)
    (hcompare : ∀ t : HorizonTime (H : ℝ),
      (((p : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ G.hitTime false k →
      ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ e ∧ ‖G.state ((p : ℝ)+t)-R.path t‖ < room)
    (hguard : ∀ t : HorizonTime (H : ℝ),∀ z : PhysicalState N n T Λ,
      ‖z.val-R.path t‖ ≤ room → ∀ i,
      |G.reads.guards false z i-G.reads.guards false (R.realPath t) i| ≤ Lg*‖z.val-R.path t‖)
    (hnegative : ∀ t : HorizonTime (H : ℝ),
      (G.native endTime false).release k ≤ (p : ℝ)+t →
      ∀ i,G.reads.guards false (R.realPath t) i < -(Lg*e)) :
    ∀ t i,((G.native endTime false).search k).event=some (t,i) → (p : ℝ)+H < t := by
  intro t i he
  by_contra hn
  have htH : t ≤ (p : ℝ)+H := le_of_not_gt hn
  have hat := ((G.native endTime false).search k).attained t i he
  let v : HorizonTime (H : ℝ) := ⟨t-p,by linarith [hat.1],by linarith⟩
  have hv : (p : ℝ)+v=t := by dsimp [v]; ring
  have hp : ∀ s j,((G.native endTime false).search k).event=some (s,j) → t ≤ s := by
    intro s j hs
    exact le_of_eq (congrArg Prod.fst (Option.some.inj (he.symm.trans hs)))
  have hc := hcompare v (by rw [hv]; exact G.pending_time_le endTime false k t hat.2.1 hp)
  rw [hv] at hc
  have hg := (hguard v (G.realPath t) hc.2.le i).trans
    (mul_le_mul_of_nonneg_left hc.1 hLg)
  have hneg := hnegative v (by rw [hv]; exact hat.1) i
  have hqual : 0 ≤ G.reads.guards false (G.realPath t) i := hat.2.2
  linarith [(abs_le.mp hg).2]

end
end MindFormal
