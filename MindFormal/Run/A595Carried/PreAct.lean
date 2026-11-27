import MindFormal.Run.A595Carried.FirstReturn
import MindFormal.Run.AccessibleOutcome.FirstEvent

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

theorem firstRecord_valid {N : ℕ} (i : Fin N) : ChronologicalHistory (firstRecord i) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n c hn
    by_cases hn0 : n=0
    · subst n; simp [firstRecord]
    · simp [firstRecord,hn0,emptyActionSlot] at hn
  · intro n m c d hnm _ hm
    have hm0 : m≠0 := by omega
    simp [firstRecord,hm0,emptyActionSlot] at hm
  · intro n m d hnm hm
    have hm0 : m≠0 := by omega
    simp [firstRecord,hm0,emptyActionSlot] at hm
  · intro n hn
    by_cases hn0 : n=0
    · simp [firstRecord,hn0] at hn
    · simp [firstRecord,hn0]

/-- Prescribed comparison records contain only the initial focus event.
They do not assert that the actual action record is empty. -/
def preActClocks {N : ℕ} (i : Fin N) : ClockHistories N :=
  fun c ↦ if c then ⟨firstRecord i,firstRecord_valid i⟩
    else ⟨emptyHistory (Fin N),emptyHistory_valid _⟩

theorem firstRecord_past {N : ℕ} (i : Fin N) {t : ℝ} (ht : 0<t) :
    actionPast t (firstRecord i)=firstRecord i := by
  apply Subtype.ext
  funext k
  by_cases hk : k=0 <;> simp [actionPast,firstRecord,hk,ht,emptyActionSlot]

theorem chronological_past_zero {N : ℕ} (h : FiniteActionHistory (Fin N))
    (hh : ChronologicalHistory h) : actionPast 0 h=emptyHistory (Fin N) := by
  apply Subtype.ext
  funext k
  cases he : (h.val k).2 with
  | inl i =>
    have ht := hh.1 k i he
    simp [actionPast,not_lt.mpr ht,emptyHistory]
  | inr u =>
    cases u
    have hz := hh.2.2.2 k he
    simp [actionPast,hz,emptyHistory,emptyActionSlot]

/-- The actual prefix agrees with the prescribed initial-focus response
through any cut before the next focus release and before its first action.
Strict-past equality, including the cut endpoint, is derived from native records. -/
theorem preAct_prefix {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c,(h c).val=nativeActionHistory (F.schedule h c))
    (i : Fin N) (hi : ((F.schedule h true).search 0).event=some (0,i))
    (a : HorizonTime H) (ha : (a:ℝ)≤F.pause true)
    (hv : ∀ k t j,((F.schedule h false).search k).event=some (t,j) → (a:ℝ)≤t) :
    ∀ t : HorizonTime H,t≤a → F.path h t=F.path (preActClocks i) t := by
  apply F.causal
  intro c
  cases c
  · rw [hh false]
    exact AccessibleOutcome.past_empty _ hv
  · change actionPast (a:ℝ) (h true).val=actionPast (a:ℝ) (firstRecord i)
    rcases a.property.1.eq_or_lt with ha0 | ha0
    · rw [← ha0,chronological_past_zero _ (h true).property,
        chronological_past_zero _ (firstRecord_valid i)]
    · rw [hh true,past_firstRecord _ i hi ha0 ha,firstRecord_past i ha0]

theorem native_before_first {N : ℕ} {g v : ℝ → Fin N → ℝ} {H p t : ℝ}
    (S : NativeSchedule g v H p) {i : Fin N}
    (he : (S.search 0).event=some (t,i)) :
    ∀ k s j,(S.search k).event=some (s,j) → t ≤ s := by
  intro k s j hs
  by_cases hk : k=0
  · subst k
    exact le_of_eq (congrArg Prod.fst (Option.some.inj (he.symm.trans hs)))
  · have h := native_event_separated S (Nat.pos_of_ne_zero hk) he hs
    linarith [S.positive_pause]

/-- Inclusive qualification of the prescribed response forces an actual
first action by H. The proof derives the action-free past in the deferring
case; a desired native event is not supplied as a premise. -/
theorem preAct_qualified_by {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (h : ClockHistories N)
    (hh : ∀ c,(h c).val=nativeActionHistory (F.schedule h c))
    (i j : Fin N) (hi : ((F.schedule h true).search 0).event=some (0,i))
    (hp : H≤F.pause true)
    (hq : 0≤F.guard false ((F.path (preActClocks i)).IccExtend F.horizon_nonneg H) j) :
    ∃ t l,((F.schedule h false).search 0).event=some (t,l) := by
  cases he : ((F.schedule h false).search 0).event with
  | some p => exact ⟨p.1,p.2,rfl⟩
  | none =>
    have hb : ∀ k t j,((F.schedule h false).search k).event=some (t,j) → H≤t := by
      intro k t j hk
      have hn := native_terminal_after (F.schedule h false) 0 k (Nat.zero_le k) he
      rw [hn] at hk
      cases hk
    have hx := preAct_prefix F h hh i hi ⟨H,F.horizon_nonneg,le_rfl⟩ hp hb
      ⟨H,F.horizon_nonneg,le_rfl⟩ le_rfl
    have hpath : (F.path h).IccExtend F.horizon_nonneg H=
        (F.path (preActClocks i)).IccExtend F.horizon_nonneg H := by
      simpa only [ContinuousMap.coe_IccExtend,IccExtend_of_mem F.horizon_nonneg _
        (show H∈Icc 0 H from ⟨F.horizon_nonneg,le_rfl⟩)] using hx
    have hneg := ((F.schedule h false).search 0).deferred he H
      ⟨by simpa only [(F.schedule h false).initial_release] using F.horizon_nonneg,le_rfl⟩ j
    change F.guard false ((F.path h).IccExtend F.horizon_nonneg H) j<0 at hneg
    rw [hpath] at hneg
    exact False.elim ((not_le_of_gt hneg) hq)

end
end MindFormal.A595Carried
