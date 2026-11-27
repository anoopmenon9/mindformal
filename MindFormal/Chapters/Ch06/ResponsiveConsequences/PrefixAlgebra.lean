import MindFormal.Chapters.Ch06.ResponsiveConsequences.CoupledTransfer
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set
open scoped BigOperators

/-- Sum of errors of completed native selections only. -/
def prefixTimeError {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (τ : Bool → ℕ → ℝ) : ℝ :=
  ∑ c : Bool, ∑ k ∈ Finset.range (P.count c), |((P.history c).val.val k).1-τ c k|

theorem prefix_error_nonneg {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (τ : Bool → ℕ → ℝ) :
    0 ≤ prefixTimeError P τ := by
  unfold prefixTimeError
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- A focus expiry (or either refractory release) inherits exactly its
selecting event's time shift; it is not a new independent error. -/
theorem prefix_expiry_error {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (τ : Bool → ℕ → ℝ)
    (c : Bool) (k : ℕ) (hk : k < P.count c) :
    |(((P.history c).val.val k).1+F.pause c)-(τ c k+F.pause c)| ≤
      prefixTimeError P τ := by
  rw [add_sub_add_right_eq_sub]
  have hclock := Finset.single_le_sum (f := fun c : Bool ↦
    ∑ k ∈ Finset.range (P.count c), |((P.history c).val.val k).1-τ c k|)
    (fun c _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
  exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk)).trans hclock

def referenceRelease {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (τ : Bool → ℕ → ℝ) (c : Bool) : ℕ → ℝ
  | 0 => 0
  | k+1 => τ c k+F.pause c

/-- The next release of an occupied native prefix is nonnegative, including
when its next search defers. -/
theorem prefix_release_nonneg {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) : 0 ≤ P.release c := by
  cases hn : P.count c with
  | zero => simp [CoupledPrefix.release,hn,(F.schedule P.history c).initial_release]
  | succ k =>
    obtain ⟨⟨t,i⟩,he⟩ := P.occupied c k (by omega)
    have ht := native_event_time_lower (F.schedule P.history c) k t i he
    have hk : 0 ≤ (k:ℝ)*F.pause c := mul_nonneg (Nat.cast_nonneg _) (F.pause_pos c).le
    change 0 ≤ (F.schedule P.history c).release (P.count c)
    rw [hn,(F.schedule P.history c).next_release k t i he]
    linarith [F.pause_pos c]

/-- Native releases inherit the last completed event's error, bounded by
the already accumulated time error. No future event enters this estimate. -/
theorem prefix_release_error {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (τ : Bool → ℕ → ℝ) (c : Bool) :
    |P.release c-referenceRelease F τ c (P.count c)| ≤ prefixTimeError P τ := by
  classical
  cases hn : P.count c with
  | zero =>
    simp only [CoupledPrefix.release,hn,(F.schedule P.history c).initial_release,referenceRelease,
      sub_self,abs_zero]
    exact prefix_error_nonneg P τ
  | succ k =>
    obtain ⟨⟨t,i⟩,he⟩ := P.occupied c k (by omega)
    have hslot : ((P.history c).val.val k).1=t := by
      rw [P.records_eq c]
      simp [nativePrefixHistory,historyTake,nativeActionHistory,hn,he]
    have hc := Finset.single_le_sum (f := fun c : Bool ↦
      ∑ k ∈ Finset.range (P.count c), |((P.history c).val.val k).1-τ c k|)
      (fun c _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
    have hk := Finset.single_le_sum (f := fun k ↦ |((P.history c).val.val k).1-τ c k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (show k < P.count c by omega))
    have hr := (F.schedule P.history c).next_release k t i he
    change |(F.schedule P.history c).release (P.count c)-_| ≤ _
    rw [hn,hr,referenceRelease,add_sub_add_right_eq_sub,← hslot]
    exact hk.trans hc

/-- One merged update charges at most the sum of its two prospective
selection costs. Expiry-only steps add zero. All old slots are preserved by
the native prefix construction, rather than by an assumed record law. -/
theorem prefix_step_bill {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (τ : Bool → ℕ → ℝ)
    (cost : Bool → ℝ) (hcost : ∀ c, 0 ≤ cost c)
    (next : ∀ c i, ((F.schedule P.history c).search (P.count c)).event=
      some (P.nextValue,i) → |P.nextValue-τ c (P.count c)| ≤ cost c) :
    prefixTimeError P.step τ ≤ prefixTimeError P τ+∑ c, cost c := by
  classical
  have slots (c : Bool) (k : ℕ) (hk : k < P.stepCount c) :
      ((P.stepHistory c).val.val k).1=
        (((nativeActionHistory (F.schedule P.history c)).val k).1) := by
    simp [CoupledPrefix.stepHistory,nativePrefixHistory,historyTake,hk]
  have old (c : Bool) (k : ℕ) (hk : k < P.count c) :
      ((P.history c).val.val k).1=(((nativeActionHistory (F.schedule P.history c)).val k).1) := by
    rw [P.records_eq c]
    simp [nativePrefixHistory,historyTake,hk]
  have per (c : Bool) :
      (∑ k ∈ Finset.range (P.stepCount c), |((P.stepHistory c).val.val k).1-τ c k|) ≤
      (∑ k ∈ Finset.range (P.count c), |((P.history c).val.val k).1-τ c k|)+cost c := by
    unfold CoupledPrefix.stepCount nativeAdvance
    split_ifs with he
    · obtain ⟨i,hi⟩ := he
      rw [Finset.sum_range_succ]
      have ho : (∑ k ∈ Finset.range (P.count c), |((P.stepHistory c).val.val k).1-τ c k|)=
          ∑ k ∈ Finset.range (P.count c), |((P.history c).val.val k).1-τ c k| := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [slots c k (by
          unfold CoupledPrefix.stepCount nativeAdvance
          rw [ite_eq_left ⟨i,hi⟩]
          exact Nat.lt_succ_of_lt (Finset.mem_range.mp hk)),← old c k (Finset.mem_range.mp hk)]
      have hn : ((P.stepHistory c).val.val (P.count c)).1=P.nextValue := by
        rw [slots c (P.count c) (by
          unfold CoupledPrefix.stepCount nativeAdvance
          rw [ite_eq_left ⟨i,hi⟩]
          omega)]
        simp [nativeActionHistory,hi]
      rw [ho,hn]
      exact add_le_add_right (next c i hi) _
    · have ho : (∑ k ∈ Finset.range (P.count c), |((P.stepHistory c).val.val k).1-τ c k|)=
          ∑ k ∈ Finset.range (P.count c), |((P.history c).val.val k).1-τ c k| := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [slots c k (by
          unfold CoupledPrefix.stepCount nativeAdvance
          rw [ite_eq_right he]
          exact Finset.mem_range.mp hk),← old c k (Finset.mem_range.mp hk)]
      rw [ho]
      exact le_add_of_nonneg_right (hcost c)
  unfold prefixTimeError
  change (∑ c, ∑ k ∈ Finset.range (P.stepCount c), |((P.stepHistory c).val.val k).1-τ c k|) ≤ _
  exact (Finset.sum_le_sum fun c _ ↦ per c).trans_eq (Finset.sum_add_distrib)

/-- The same native update preserves every completed label and appends
only the winner proved for its current search. -/
theorem prefix_step_labels {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (w : Bool → ℕ → Fin N)
    (old : ∀ c k, k < P.count c → ((P.history c).val.val k).2=Sum.inl (w c k))
    (next : ∀ c i, ((F.schedule P.history c).search (P.count c)).event=
      some (P.nextValue,i) → i=w c (P.count c)) :
    ∀ c k, k < P.step.count c → ((P.step.history c).val.val k).2=Sum.inl (w c k) := by
  classical
  intro c k hk
  change k < P.stepCount c at hk
  change ((P.stepHistory c).val.val k).2=_
  have hslot : ((P.stepHistory c).val.val k).2=
      (((nativeActionHistory (F.schedule P.history c)).val k).2) := by
    simp [CoupledPrefix.stepHistory,nativePrefixHistory,historyTake,hk]
  rw [hslot]
  by_cases ho : k < P.count c
  · have he := old c k ho
    rw [P.records_eq c] at he
    simpa [nativePrefixHistory,historyTake,ho] using he
  · have hn : ∃ i, ((F.schedule P.history c).search (P.count c)).event=
        some (P.nextValue,i) := by
      by_contra hn
      simp only [CoupledPrefix.stepCount,nativeAdvance,ite_eq_right hn] at hk
      exact ho hk
    obtain ⟨i,hi⟩ := hn
    have hk' : k=P.count c := by
      have hex : ∃ a, ((F.schedule P.history c).search (P.count c)).event=
          some (P.nextValue,a) := ⟨i,hi⟩
      simp only [CoupledPrefix.stepCount,nativeAdvance,ite_eq_left hex] at hk
      omega
    subst k
    simpa [nativeActionHistory,hi] using congrArg (Sum.inl (β := Unit)) (next c i hi)

end
end MindFormal.ResponsiveConsequences
