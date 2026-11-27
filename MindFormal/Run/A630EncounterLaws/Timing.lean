import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Run.NativeHistory
import MindFormal.Tools.A630EncounterLaws.Spacing

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- The event witness is the actual carried IV/V slot, including its
residual release. It is not an assumed reference winner. -/
theorem actual_slot {H : ℝ≥0} {ω : Ω} {a : A} {c : Bool} {k : ℕ}
    {t : ℝ} {i : Fin (N a)}
    (h : (r.records H ω a c).val.val k=(t,Sum.inl i)) :
    ((r.nativeSchedule H ω a c).search k).event=some (t,i) := by
  rw [r.native_record_slot] at h
  change (match ((r.nativeSchedule H ω a c).search k).event with
    | none => emptyActionSlot (Fin (N a)) | some p => (p.1,Sum.inl p.2))=(t,Sum.inl i) at h
  cases he : ((r.nativeSchedule H ω a c).search k).event with
  | none => simp [he,emptyActionSlot] at h
  | some p =>
    simp only [he] at h
    have ht := congrArg Prod.fst h
    have hi := Sum.inl.inj (congrArg Prod.snd h)
    have hp : p=(t,i) := Prod.ext ht hi
    simp only [hp]

def occupiedWindow (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (entry length : ℝ) : Set ℕ :=
  {k | ∃ i, ((r.records H ω a c).val.val k).2=Sum.inl i ∧
    entry ≤ ((r.records H ω a c).val.val k).1 ∧
      ((r.records H ω a c).val.val k).1 ≤ entry+length}

theorem native_window_count (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (entry length : ℝ) :
    (occupiedWindow r H ω a c entry length).ncard ≤
      1+⌊length/(r.member a).pause c⌋₊ := by
  apply spaced_window_count _ (fun k ↦ ((r.records H ω a c).val.val k).1) (r.pause_positive a c)
  · intro k hk
    obtain ⟨i,_,hl,hu⟩ := hk
    exact ⟨hl,hu⟩
  · intro k hk l hl hkl
    obtain ⟨i,hi,_,_⟩ := hk
    obtain ⟨j,hj,_,_⟩ := hl
    have hi' : (r.records H ω a c).val.val k=
        (((r.records H ω a c).val.val k).1,Sum.inl i) := Prod.ext rfl hi
    have hj' : (r.records H ω a c).val.val l=
        (((r.records H ω a c).val.val l).1,Sum.inl j) := Prod.ext rfl hj
    exact native_event_separated (r.nativeSchedule H ω a c) hkl
      (actual_slot r hi') (actual_slot r hj')

theorem native_serial_elapsed (H : ℝ≥0) (ω : Ω) (a : A) {d : ℕ} (hd : 0 < d)
    (index : Fin d → ℕ) (ordered : StrictMono index) (time : Fin d → ℝ)
    (label : Fin d → Fin (N a))
    (slots : ∀ k, (r.records H ω a true).val.val (index k)=(time k,Sum.inl (label k))) :
    ((d-1:ℕ):ℝ)*(r.member a).pause true ≤ time ⟨d-1,by omega⟩-time ⟨0,hd⟩ := by
  apply serial_elapsed hd time
  intro k hk
  exact native_event_separated (r.nativeSchedule H ω a true)
    (ordered (by change k < k+1; omega))
    (actual_slot r (slots ⟨k,by omega⟩)) (actual_slot r (slots ⟨k+1,hk⟩))

end
end MindFormal.A630EncounterLaws
