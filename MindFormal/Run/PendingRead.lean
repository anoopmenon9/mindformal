import MindFormal.Run.PendingClock
import MindFormal.Run.PendingNative
import MindFormal.Run.PendingGlobal
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Complete guard and ranking margins are transported from a full physical
reference only while the original next act is pending. Qualified releases
and arbitrary accepted label sets use the native maximum rule. The attained
full-state enclosure is retained for the next returned phase. -/
theorem PhysicalGlobalData.pending_read (G : PhysicalGlobalData N n T Λ)
    (endTime p H : ℝ≥0) (k : ℕ) {dr : MindDriftData (Fin N) n T Λ}
    (R : LearningReference dr H) (lo hi : HorizonTime (H : ℝ))
    (C : Set (Fin N)) (a : Fin N) {e room Lg Lf : ℝ}
    (hLg : 0 ≤ Lg) (hLf : 0 ≤ Lf)
    (hrelease : (p : ℝ) ≤ (G.native endTime false).release k ∧
      (G.native endTime false).release k ≤ (p : ℝ)+lo)
    (hlh : lo ≤ hi) (hend : (p : ℝ)+hi ≤ endTime)
    (hcompare : ∀ t : HorizonTime (H : ℝ),
      (((p : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ G.hitTime false k →
      ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ e ∧ ‖G.state ((p : ℝ)+t)-R.path t‖ < room)
    (hguard : ∀ t : HorizonTime (H : ℝ), ∀ z : PhysicalState N n T Λ,
      ‖z.val-R.path t‖ ≤ room → ∀ i,
      |G.reads.guards false z i-G.reads.guards false (R.realPath t) i| ≤
        Lg*‖z.val-R.path t‖)
    (hscore : ∀ t : HorizonTime (H : ℝ), ∀ z : PhysicalState N n T Λ,
      ‖z.val-R.path t‖ ≤ room → ∀ i,
      |G.reads.scores false z i-G.reads.scores false (R.realPath t) i| ≤
        Lf*‖z.val-R.path t‖)
    (hbefore : ∀ t : HorizonTime (H : ℝ),
      (G.native endTime false).release k ≤ (p : ℝ)+t → t < lo →
      ∀ i,G.reads.guards false (R.realPath t) i < -(Lg*e))
    (hready : Lg*e ≤ G.reads.guards false (R.realPath hi) a)
    (houtside : ∀ t : HorizonTime (H : ℝ), t ∈ Icc lo hi →
      ∀ i,i ∉ C → -(Lg*e) ≤ G.reads.guards false (R.realPath t) i →
      ∃ w,Lg*e ≤ G.reads.guards false (R.realPath t) w ∧
        G.reads.scores false (R.realPath t) i+2*(Lf*e) <
          G.reads.scores false (R.realPath t) w) :
    ∃ t : HorizonTime (H : ℝ), t ∈ Icc lo hi ∧ ∃ i ∈ C,
      ((G.native endTime false).search k).event = some ((p : ℝ)+t,i) ∧
      ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ e := by
  change (lo : ℝ) ≤ (hi : ℝ) at hlh
  let S := (G.native endTime false).search k
  have err (t : ℝ) (ht : t ∈ Icc ((G.native endTime false).release k) ((p : ℝ)+hi))
      (hp : ∀ s i,S.event = some (s,i) → t ≤ s) :
      ∃ v : HorizonTime (H : ℝ), (p : ℝ)+v=t ∧
        ‖G.state t-R.path v‖ ≤ e ∧ ‖G.state t-R.path v‖ < room ∧
        (∀ i,|G.reads.guards false (G.realPath t) i-
          G.reads.guards false (R.realPath v) i| ≤ Lg*e) ∧
        (∀ i,|G.reads.scores false (G.realPath t) i-
          G.reads.scores false (R.realPath v) i| ≤ Lf*e) := by
    let v : HorizonTime (H : ℝ) :=
      ⟨t-p,by linarith [ht.1,hrelease.1],by linarith [ht.2,hi.property.2]⟩
    have heq : (p : ℝ)+v=t := by dsimp [v]; ring
    have hc := hcompare v (by rw [heq]; exact G.pending_time_le endTime false k t (ht.2.trans hend) hp)
    rw [heq] at hc
    refine ⟨v,heq,hc.1,hc.2,?_,?_⟩
    · intro i
      exact (hguard v (G.realPath t) hc.2.le i).trans (mul_le_mul_of_nonneg_left hc.1 hLg)
    · intro i
      exact (hscore v (G.realPath t) hc.2.le i).trans (mul_le_mul_of_nonneg_left hc.1 hLf)
  obtain ⟨t,ht,i,hiC,he⟩ := S.pending_answers C a hrelease.2
    (by linarith [hlh]) hend (by
      intro t ht hp j
      obtain ⟨v,hv,_,_,hg,_⟩ := err t ⟨ht.1,by linarith [ht.2,hlh]⟩ hp
      have hvlo : v < lo := by change (v : ℝ) < lo; linarith [ht.2]
      have hvr : (G.native endTime false).release k ≤ (p : ℝ)+v := by rw [hv]; exact ht.1
      have hb := hbefore v hvr hvlo j
      change G.reads.guards false (G.realPath t) j < 0
      linarith [(abs_le.mp (hg j)).2]) (by
      intro hp
      obtain ⟨v,hv,_,_,hg,_⟩ := err ((p : ℝ)+hi)
        ⟨hrelease.2.trans (by linarith [hlh]),le_rfl⟩ hp
      have hvhi : v=hi := Subtype.ext (by linarith [hv])
      subst v
      change 0 ≤ G.reads.guards false (G.realPath ((p : ℝ)+hi)) a
      linarith [(abs_le.mp (hg a)).1]) (by
      intro t ht hp j hj hgj
      obtain ⟨v,hv,_,_,hg,hf⟩ := err t ⟨hrelease.2.trans ht.1,ht.2⟩ hp
      have hvwin : v ∈ Icc lo hi := by
        constructor <;> change (_ : ℝ) ≤ _ <;> linarith [ht.1,ht.2]
      have hgj' : 0 ≤ G.reads.guards false (G.realPath t) j := hgj
      obtain ⟨w,hw,hfw⟩ := houtside v hvwin j hj (by linarith [(abs_le.mp (hg j)).2])
      refine ⟨w,?_,?_⟩
      · linarith [(abs_le.mp (hg w)).1]
      · linarith [(abs_le.mp (hf j)).2,(abs_le.mp (hf w)).1])
  have hp : ∀ s j,S.event = some (s,j) → t ≤ s := by
    intro s j hs
    exact le_of_eq (congrArg Prod.fst (Option.some.inj (he.symm.trans hs)))
  obtain ⟨v,hv,hve,_⟩ := err t ⟨hrelease.2.trans ht.1,ht.2⟩ hp
  refine ⟨v,?_,i,hiC,?_,?_⟩
  · constructor <;> change (_ : ℝ) ≤ _ <;> linarith [ht.1,ht.2]
  · simpa only [hv] using he
  · simpa only [hv] using hve

end
end MindFormal
