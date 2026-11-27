import MindFormal.Run.PendingBox
import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Judgment
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}

/-- The first numerical event or the first deferred search is a defined
functional of the existing native schedule. Earlier nonnumerical actions
retain their own times, pauses and returned inputs. -/
def numberOrDeferred (S : NativeSchedule guard score H pause)
    (numbers : Set (Fin N)) (after : ℝ) (k : ℕ) : Prop :=
  match (S.search k).event with
  | none => True
  | some e => after ≤ e.1 ∧ e.2 ∈ numbers

private theorem numberOrDeferred_exists (S : NativeSchedule guard score H pause)
    (numbers : Set (Fin N)) (after : ℝ) : ∃ k, numberOrDeferred S numbers after k := by
  refine ⟨⌊H/pause⌋₊+1,?_⟩
  unfold numberOrDeferred
  cases he : (S.search (⌊H/pause⌋₊+1)).event with
  | none => trivial
  | some e => have hc := native_event_index_cap S he; omega

def firstNumberIndex (S : NativeSchedule guard score H pause)
    (numbers : Set (Fin N)) (after : ℝ) : ℕ := Nat.find (numberOrDeferred_exists S numbers after)

def numberCut (S : NativeSchedule guard score H pause) (numbers : Set (Fin N)) (after : ℝ) : ℝ :=
  ((S.search (firstNumberIndex S numbers after)).event).elim H Prod.fst

theorem firstNumber_prior (S : NativeSchedule guard score H pause)
    (numbers : Set (Fin N)) (after : ℝ) {k : ℕ} (hk : k < firstNumberIndex S numbers after) :
    ∃ t j, (S.search k).event=some (t,j) ∧ (j ∉ numbers ∨ t < after) := by
  have hn := Nat.find_min (numberOrDeferred_exists S numbers after) hk
  unfold numberOrDeferred at hn
  cases he : (S.search k).event with
  | none => simp [he] at hn
  | some e => exact ⟨e.1,e.2,rfl,by simpa only [he,not_and_or,not_le,or_comm] using hn⟩

theorem numberCut_mem (S : NativeSchedule guard score H pause)
    (numbers : Set (Fin N)) (after : ℝ) (hH : 0 ≤ H) : numberCut S numbers after ∈ Icc 0 H := by
  unfold numberCut
  cases he : (S.search (firstNumberIndex S numbers after)).event with
  | none => exact ⟨hH,le_rfl⟩
  | some e =>
    have ha := (S.search (firstNumberIndex S numbers after)).attained e.1 e.2 he
    have hl := native_event_time_lower S (firstNumberIndex S numbers after) e.1 e.2 he
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) S.positive_pause.le).trans hl,ha.2.1⟩

/-- AN9 at the actual first numerical search. A pending reference stops at
its hit, or at H if no numerical event occurs. Qualification at H is only
used in the latter case; the reference is never propagated past an answer. -/
theorem first_number_of_pending_scores (S : NativeSchedule guard score H pause)
    (numbers : Set (Fin N)) (after : ℝ) (w : Fin N) (bar : ℝ)
    (hH : 0 ≤ H) (hw : w ∈ numbers)
    (output : Fin N → Bool)
    (houtput : ∀ j ∈ numbers, output j=true)
    (hguard : ∀ t j, guard t j=if output j then score t j-bar else -1)
    (reference error : ℝ → Fin N → ℝ)
    (bounds : ∀ t ∈ Icc 0 (numberCut S numbers after), ∀ j,
      |score t j-reference t j| ≤ error t j)
    (release : S.release (firstNumberIndex S numbers after) ≤ H)
    (qualifies : bar < reference H w-error H w)
    (rivals : ∀ t ∈ Icc after H, ∀ j ∈ numbers, j ≠ w → reference t j+error t j < bar) :
    ∃ t ∈ Icc 0 H, after ≤ t ∧ (S.search (firstNumberIndex S numbers after)).event=some (t,w) ∧
      ∀ k < firstNumberIndex S numbers after,
        ∃ s j, (S.search k).event=some (s,j) ∧ (j ∉ numbers ∨ s < after) := by
  have hchosen := Nat.find_spec (numberOrDeferred_exists S numbers after)
  change numberOrDeferred S numbers after (firstNumberIndex S numbers after) at hchosen
  cases hit : (S.search (firstNumberIndex S numbers after)).event with
  | none =>
    have hc : numberCut S numbers after=H := by simp [numberCut,hit]
    have hb := (abs_le.mp (bounds H (by rw [hc]; exact ⟨hH,le_rfl⟩) w)).1
    have hq : 0 ≤ guard H w := by
      rw [hguard,ite_eq_left (houtput w hw)]
      linarith
    exact False.elim ((not_lt_of_ge hq)
      ((S.search (firstNumberIndex S numbers after)).deferred hit H ⟨release,le_rfl⟩ w))
  | some e =>
    have hh : after ≤ e.1 ∧ e.2 ∈ numbers := by simpa [numberOrDeferred,hit] using hchosen
    have hj := hh.2
    have ht : e.1 ∈ Icc 0 H := by
      simpa [numberCut,hit] using numberCut_mem S numbers after hH
    have heq : e.2=w := by
      by_contra hne
      have hb := (abs_le.mp (bounds e.1
        (by simpa [numberCut,hit] using (show e.1 ∈ Icc 0 e.1 from ⟨ht.1,le_rfl⟩)) e.2)).2
      have hq := ((S.search (firstNumberIndex S numbers after)).attained e.1 e.2 hit).2.2
      rw [hguard,ite_eq_left (houtput e.2 hj)] at hq
      linarith [rivals e.1 ⟨hh.1,ht.2⟩ e.2 hj hne]
    refine ⟨e.1,ht,hh.1,?_,fun k hk ↦ firstNumber_prior S numbers after hk⟩
    exact congrArg some (Prod.ext rfl heq)

/-- Selecting the first numerical slot is measurable on the original native
record. Neither a new observation process nor a supplied selection law is used. -/
theorem firstNumber_record_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (numbers : Set (Fin N)) (after : ℝ) :
    Measurable (fun ω ↦ E.supportRecord H false
      (firstNumberIndex ((E.supportHistory ω).native H false) numbers after) ω) := by
  let ready : Set (ActionSlot (Fin N)) :=
    {r | r.2=Sum.inr () ∨ (after ≤ r.1 ∧ r.2 ∈ Sum.inl '' numbers)}
  have hr : MeasurableSet ready :=
    ((measurableSet_singleton (Sum.inr ())).preimage measurable_snd).union
      ((measurableSet_Ici.preimage measurable_fst).inter
        ((MeasurableSet.of_discrete : MeasurableSet (Sum.inl '' numbers : Set (Fin N ⊕ Unit))).preimage measurable_snd))
  have hp (k : ℕ) : MeasurableSet {ω |
      numberOrDeferred ((E.supportHistory ω).native H false) numbers after k} := by
    convert hr.preimage (E.support_record_measurable H false k) using 1
    ext ω
    change numberOrDeferred ((E.supportHistory ω).native H false) numbers after k ↔
      E.supportRecord H false k ω ∈ ready
    rw [E.support_record_eq]
    cases he : (((E.supportHistory ω).native H false).search k).event with
    | none => simp [numberOrDeferred,he,ready,emptyActionSlot]
    | some e => simp [numberOrDeferred,he,ready]
  exact Measurable.find (fun k ↦ E.support_record_measurable H false k) hp
    (fun ω ↦ numberOrDeferred_exists ((E.supportHistory ω).native H false) numbers after)

end
end MindFormal.Judgment
