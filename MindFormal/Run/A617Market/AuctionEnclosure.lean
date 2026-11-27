import MindFormal.Run.A617Market.AuctionFull

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open Set MeasureTheory GroupsWorld A595Trade
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A slot is certified from full path inequalities, or is genuinely
unqualified through its own residual release and the horizon. Refusals,
invalid submissions and cancellation labels are ordinary active slots. -/
inductive SlotBracket (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : Fin N) (k : ℕ) (reference : ActionSlot (Fin (M a))) where
  | act (C : EnclosedSlot r H ω a k) (label : reference.2=Sum.inl C.winner)
  | vacant (eg : ℝ) (g : ℝ → Fin (M a) → ℝ)
      (err : ∀ t ∈ Icc (r.nativeRelease H ω a false k) H,∀ i,
        |r.nativeGuard H ω a false t i-g t i|≤eg)
      (neg : ∀ t ∈ Icc (r.nativeRelease H ω a false k) H,∀ i,g t i < -eg)
      (label : reference=emptyActionSlot (Fin (M a)))

namespace SlotBracket
variable {r : ObservedContinuation μ ℱ (Fin N) M n V Λ J}
  {H : ℝ≥0} {ω : Ω} {a : Fin N} {k : ℕ} {ref : ActionSlot (Fin (M a))}

def lo : SlotBracket r H ω a k ref → ℝ
  | .act C _ => C.L | .vacant _ _ _ _ _ => 0

def hi : SlotBracket r H ω a k ref → ℝ
  | .act C _ => C.U | .vacant _ _ _ _ _ => 0

theorem slot (C : SlotBracket r H ω a k ref) :
    ∃ t ∈ Icc C.lo C.hi,(r.records H ω a false).val.val k=(t,ref.2) := by
  cases C with
  | act C hl =>
    obtain ⟨t,ht,hs⟩ := C.slot
    exact ⟨t,ht,by simpa only [hl] using hs⟩
  | vacant eg g err neg hl =>
    have hh := r.native_defers H ω a false k (fun t ht i ↦ by
      have he := (abs_le.mp (err t ht i)).2
      linarith [neg t ht i])
    exact ⟨0,⟨le_rfl,le_rfl⟩,by simpa only [hl,emptyActionSlot] using hh⟩

theorem empty_iff (C : SlotBracket r H ω a k ref) :
    (r.records H ω a false).val.val k=emptyActionSlot (Fin (M a)) ↔
      ref=emptyActionSlot (Fin (M a)) := by
  cases C with
  | act C hl =>
    obtain ⟨t,_,hs⟩ := C.slot
    simp only [hs,emptyActionSlot,Prod.mk.injEq,Sum.inl_ne_inr,and_false,false_iff]
    intro he
    have := congrArg Prod.snd he
    rw [hl] at this
    contradiction
  | vacant eg g err neg hl =>
    have hh := r.native_defers H ω a false k (fun t ht i ↦ by
      have he := (abs_le.mp (err t ht i)).2
      linarith [neg t ht i])
    simp only [hh,hl]

end SlotBracket

/-- Window inequalities preserve the complete order relation, including
fixed-queue ties when their point windows coincide. An ordering strip
failure is charged to the same common-event bill as any other stream error. -/
theorem native_full_snapshot {K : Type*}
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J) (H : ℝ≥0) (ω : Ω)
    (ref : Histories M)
    (C : ∀ a k,SlotBracket r H ω a k ((ref a).val k))
    (priority : ∀ s t : Slot N (fullCap ref),∀ u ∈ Icc (C s.1 s.2.val).lo (C s.1 s.2.val).hi,
      ∀ v ∈ Icc (C t.1 t.2.val).lo (C t.1 t.2.val).hi,
      (u<v ∨ u=v ∧ ordinal s≤ordinal t) ↔
        (((ref s.1).val s.2.val).1<((ref t.1).val t.2.val).1 ∨
          ((ref s.1).val s.2.val).1=((ref t.1).val t.2.val).1 ∧ ordinal s≤ordinal t))
    (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K) :
    fullSnapshot price meaning initial (nativeHistories r H ω)=fullSnapshot price meaning initial ref := by
  have hc : fullCap (nativeHistories r H ω)=fullCap ref := by
    apply Nat.find_congr'
    intro k
    exact forall_congr' fun a ↦ forall_congr' fun j ↦
      imp_congr_right fun _ ↦ (C a j).empty_iff
  unfold fullSnapshot
  rw [hc]
  apply congrArg (fun c ↦ run price initial (decode meaning c))
  apply Prod.ext
  · funext s t
    obtain ⟨u,hu,hs⟩ := (C s.1 s.2.val).slot
    obtain ⟨v,hv,ht⟩ := (C t.1 t.2.val).slot
    simp only [encode,nativeHistories,hs,ht]
    by_cases h : u<v ∨ u=v ∧ ordinal s≤ordinal t
    · simp only [h,(priority s t u hu v hv).mp h,decide_true]
    · have hr := mt (priority s t u hu v hv).mpr h
      simp only [h,hr,decide_false]
  · funext s
    obtain ⟨u,_,hs⟩ := (C s.1 s.2.val).slot
    simp only [encode,nativeHistories,hs]

end
end MindFormal.A617Market.Auction
