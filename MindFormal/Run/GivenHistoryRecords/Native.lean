import MindFormal.Run.GivenCompleteHistory.Read
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Literal finite-window native searches of a supplied history. The added
guard carries the entering release; it never resets an ongoing clock. -/
namespace MindFormal.GivenHistoryRecords
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

variable (r : ObservedContinuation μ ℱ A N n V Λ J)

def nativePath (H : ℝ≥0) (a : A) (ω : Ω) (t : ℝ) :=
  (retractPath (processPath (r.continuous a) H ω)).IccExtend H.property t

def score (H : ℝ≥0) (a : A) (ω : Ω) (t : ℝ) (i : Fin (N a)) : ℝ :=
  (r.member a).reads.scores false (nativePath r H a ω t) i

def guard (H : ℝ≥0) (a : A) (ω : Ω) (t : ℝ) (i : Fin (N a)) : ℝ :=
  (r.member a).reads.guards false (nativePath r H a ω t) i

def schedule (H : ℝ≥0) (a : A) (ω : Ω) :=
  carriedPathSchedule (r.member a).reads (r.member a).pause (r.pause_positive a)
    (r.release a ω) H.property (processPath (r.continuous a) H ω) false

def release (H : ℝ≥0) (a : A) (ω : Ω) (k : ℕ) : ℝ :=
  max ((schedule r H a ω).release k) (r.release a ω false)

def search (H : ℝ≥0) (a : A) (ω : Ω) (k : ℕ) :
    NativeSearch (guard r H a ω) (score r H a ω) (release r H a ω k) H :=
  ((schedule r H a ω).search k).fromResidual (r.release a ω false)
    (fun _ ↦ by fun_prop)

theorem guard_eq (H : ℝ≥0) (a : A) (ω : Ω) (t : ℝ) (j : Fin (N a)) :
    guard r H a ω t j = if (r.member a).reads.outputs j then
      score r H a ω t j - (r.member a).reads.actionBar else -1 := by
  simp only [guard, score, PhysicalNativeReads.guards, PhysicalNativeReads.scores,
    ContinuousMap.coe_mk, Bool.false_eq_true, ite_false]

theorem initial_release (H : ℝ≥0) (a : A) (ω : Ω) :
    release r H a ω 0 = r.release a ω false := by
  rw [release, (schedule r H a ω).initial_release,
    max_eq_right (r.release a ω false).coe_nonneg]

theorem next_release (H : ℝ≥0) (a : A) (ω : Ω) {k : ℕ} {t : ℝ}
    {i : Fin (N a)} (he : (search r H a ω k).event = some (t, i)) :
    release r H a ω (k+1) = t + (r.member a).pause false := by
  have ht := (search r H a ω k).attained t i he
  unfold release
  rw [(schedule r H a ω).next_release k t i he]
  have hd : (r.release a ω false : ℝ) ≤ t := (le_max_right _ _).trans ht.1
  exact max_eq_left (by linarith [(r.pause_positive a false)])

theorem record_slot (H : ℝ≥0) (a : A) (ω : Ω) (k : ℕ) :
    (r.records H ω a false).val.val k =
      match (search r H a ω k).event with
      | none => emptyActionSlot (Fin (N a))
      | some p => (p.1, Sum.inl p.2) := by
  unfold ObservedContinuation.records carriedProcRecords carriedPathRecords
  dsimp only
  rw [carriedPathRecord_val]
  unfold search schedule guard score nativePath
  dsimp only [NativeSearch.fromResidual]
  split <;> rename_i he <;> simp_all only


/-- Complete score windows imply the actual native winners and times.
The first certificate bounds the actual entering release on both sides. -/
theorem windows (H : ℝ≥0) (a : A) (ω : Ω) {K : ℕ}
    (label : Fin K → Fin (N a)) (center radius phase : Fin K → ℝ)
    (_hr : ∀ q, 0 ≤ radius q) (hH : ∀ q, center q+radius q ≤ H)
    (hout : ∀ q, (r.member a).reads.outputs (label q)=true)
    (before : ∀ q t, phase q ≤ t → t < center q-radius q →
      ∀ j, (r.member a).reads.outputs j=true →
        score r H a ω t j < (r.member a).reads.actionBar)
    (winner : ∀ q, (r.member a).reads.actionBar ≤
      score r H a ω (center q+radius q) (label q))
    (rivals : ∀ q, ∀ t ∈ Icc (center q-radius q) (center q+radius q), ∀ j,
      j ≠ label q → (r.member a).reads.outputs j=true →
      (r.member a).reads.actionBar ≤ score r H a ω t j →
      score r H a ω t j ≤ score r H a ω t (label q) ∧
      (score r H a ω t j=score r H a ω t (label q) → label q ≤ j))
    (initial : ∀ h : 0<K, phase ⟨0,h⟩ ≤ (r.release a ω false : ℝ) ∧
      (r.release a ω false : ℝ) ≤ center ⟨0,h⟩+radius ⟨0,h⟩)
    (next : ∀ (q : Fin K) (h : q.val+1<K),
      phase ⟨q.val+1,h⟩ ≤ center q-radius q+(r.member a).pause false ∧
      center q+radius q+(r.member a).pause false ≤
        center ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩) :
    ∀ q, ∃ t, (search r H a ω q.val).event=some (t,label q) ∧
      (r.records H ω a false).val.val q.val=(t,Sum.inl (label q)) ∧
      |t-center q| ≤ radius q := by
  have step (q : Fin K) (hrel : phase q ≤ release r H a ω q.val ∧
      release r H a ω q.val ≤ center q+radius q) :
      ∃ t, (search r H a ω q.val).event=some (t,label q) ∧
        t ∈ Icc (center q-radius q) (center q+radius q) := by
    have hq : 0 ≤ guard r H a ω (center q+radius q) (label q) := by
      rw [guard_eq,ite_eq_left (hout q)]; linarith [winner q]
    obtain ⟨t,j,he,htu⟩ := native_qualified_by (search r H a ω q.val)
      ⟨hrel.2,hH q⟩ (label q) hq
    have ha := (search r H a ω q.val).attained t j he
    have hoj : (r.member a).reads.outputs j=true := by
      by_contra hn
      have h := ha.2.2
      rw [guard_eq,ite_eq_right hn] at h
      norm_num at h
    have hjq : (r.member a).reads.actionBar ≤ score r H a ω t j := by
      have h := ha.2.2
      rw [guard_eq,ite_eq_left hoj] at h
      linarith
    have htl : center q-radius q ≤ t := by
      by_contra hn
      linarith [before q t (hrel.1.trans ha.1) (lt_of_not_ge hn) j hoj]
    have hj : j=label q := by
      by_contra hn
      have hs := rivals q t ⟨htl,htu⟩ j hn hoj hjq
      have hiq : 0 ≤ guard r H a ω t (label q) := by
        rw [guard_eq,ite_eq_left (hout q)]; linarith
      have hm := (search r H a ω q.val).maximal t j he (label q) hiq
      change score r H a ω t (label q) ≤ score r H a ω t j at hm
      have heq := le_antisymm hm hs.1
      have hp := (search r H a ω q.val).priority t j he (label q) hiq heq
      exact hn (le_antisymm hp (hs.2 heq.symm))
    exact ⟨t,hj ▸ he,htl,htu⟩
  have rel : ∀ k (hk : k<K), phase ⟨k,hk⟩ ≤ release r H a ω k ∧
      release r H a ω k ≤ center ⟨k,hk⟩+radius ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; rw [initial_release]; exact initial hk
    | succ k ih =>
      intro hk
      have hk' : k<K := by omega
      obtain ⟨t,he,ht⟩ := step ⟨k,hk'⟩ (ih hk')
      rw [next_release r H a ω he]
      have hn := next ⟨k,hk'⟩ hk
      constructor <;> linarith [ht.1,ht.2,hn.1,hn.2]
  intro q
  obtain ⟨t,he,ht⟩ := step q (rel q.val q.isLt)
  exact ⟨t,he,by rw [record_slot,he],
    abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

theorem absent (H : ℝ≥0) (a : A) (ω : Ω) (i : Fin (N a))
    (upper : ∀ t ∈ Icc 0 (H : ℝ),
      score r H a ω t i < (r.member a).reads.actionBar) :
    ∀ k t, (search r H a ω k).event ≠ some (t,i) := by
  intro k t he
  have ha := (search r H a ω k).attained t i he
  have h0 : 0 ≤ t := (le_max_right _ _).trans ha.1 |>
    (r.release a ω false).coe_nonneg.trans
  have h := ha.2.2
  rw [guard_eq] at h
  split_ifs at h
  · linarith [upper t ⟨h0,ha.2.1⟩]
  · norm_num at h

end
end MindFormal.GivenHistoryRecords
