import MindFormal.Run.A907OutputSupport.Support
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! The member's action stream. A recorded action keeps its time and label at
every later horizon, is an output content, comes at or after the start release
and at least one pause after the previous action. A finite letter word is a
prefix of the stream when its letters are the first actions: their labels, with
times in the letters' time cells. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory GroupsWorld A897NativeProbability
open scoped NNReal

section Slots
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

theorem slot_event {H : ℝ≥0} {ω : Ω} {a : A} {c : Bool} {k : ℕ} {t : ℝ} {j : Fin (N a)}
    (h : (r.records H ω a c).val.val k = (t, Sum.inl j)) :
    (r.nativeSearch H ω a c k).event = some (t, j) := by
  rw [r.native_record_slot] at h
  cases he : (r.nativeSearch H ω a c k).event with
  | none =>
    rw [he] at h
    simp [emptyActionSlot] at h
  | some p =>
    rw [he] at h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    rw [← h.1, ← h.2]

/-- A recorded action keeps its slot at every later horizon. -/
theorem slot_stable {S T : ℝ≥0} (hST : S ≤ T) {ω : Ω} {a : A} {c : Bool} {k : ℕ} {t : ℝ}
    {j : Fin (N a)} (h : (r.records S ω a c).val.val k = (t, Sum.inl j)) :
    (r.records T ω a c).val.val k = (t, Sum.inl j) := by
  have hp := congrArg (fun h ↦ (h c).val.val k) (r.records_prefix hST ω a)
  simp only [cutClocks] at hp
  rw [censorHistory_val] at hp
  split_ifs at hp with hle
  · rw [← hp, h]
  · rw [h] at hp
    simp [emptyActionSlot] at hp

/-- A recorded action is an output content. -/
theorem slot_output {H : ℝ≥0} {ω : Ω} {a : A} {k : ℕ} {t : ℝ} {j : Fin (N a)}
    (h : (r.records H ω a false).val.val k = (t, Sum.inl j)) :
    (r.member a).reads.outputs j = true := by
  have hg := ((r.nativeSearch H ω a false k).attained t j (slot_event r h)).2.2
  by_contra hj
  have hf : (r.member a).reads.outputs j = false := by simpa using hj
  have hneg : r.nativeGuard H ω a false t j = -1 := by
    unfold ObservedContinuation.nativeGuard
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
      ↓reduceIte, hf]
  rw [hneg] at hg
  norm_num at hg

/-- The first action comes at or after the start release. -/
theorem slot_release {H : ℝ≥0} {ω : Ω} {a : A} {c : Bool} {t : ℝ} {j : Fin (N a)}
    (h : (r.records H ω a c).val.val 0 = (t, Sum.inl j)) :
    ((r.release a ω c : ℝ≥0) : ℝ) ≤ t := by
  have hat := ((r.nativeSearch H ω a c 0).attained t j (slot_event r h)).1
  exact (le_max_right _ _).trans hat

/-- Each action comes at least one pause after the previous one. -/
theorem slot_gap {H : ℝ≥0} {ω : Ω} {a : A} {c : Bool} {k : ℕ} {t t' : ℝ} {j j' : Fin (N a)}
    (h : (r.records H ω a c).val.val k = (t, Sum.inl j))
    (h' : (r.records H ω a c).val.val (k + 1) = (t', Sum.inl j')) :
    t + (r.member a).pause c ≤ t' := by
  have he : ((r.nativeSchedule H ω a c).search k).event = some (t, j) := slot_event r h
  have hrel := (r.nativeSchedule H ω a c).next_release k t j he
  have hat := ((r.nativeSearch H ω a c (k + 1)).attained t' j' (slot_event r h')).1
  have hle : (r.nativeSchedule H ω a c).release (k + 1) ≤ t' := (le_max_left _ _).trans hat
  rw [hrel] at hle
  exact hle

end Slots

section Prefix
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J) (a : A) {X : Type*}

/-- A finite letter word is a prefix of the member's action stream: by some
horizon, its `k`-th letter is the `k`-th action, with label `lab` and time in
the letter's cell. -/
def StreamPrefix (lab : X → Fin (N a)) (cell : X → Set ℝ) (ω : Ω) (l : List X) : Prop :=
  ∃ H : ℝ≥0, ∀ k (hk : k < l.length), ∃ t ∈ cell l[k],
    (r.records H ω a false).val.val k = (t, Sum.inl (lab l[k]))

/-- Two prefixes of one stream are prefixes of each other, when one slot
reads as at most one letter. -/
theorem streamPrefix_coherent {lab : X → Fin (N a)} {cell : X → Set ℝ}
    (hread : ∀ x y t, lab x = lab y → t ∈ cell x → t ∈ cell y → x = y) {ω : Ω}
    {l l' : List X} (h : StreamPrefix r a lab cell ω l) (h' : StreamPrefix r a lab cell ω l') :
    l <+: l' ∨ l' <+: l := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨H', hH'⟩ := h'
  have key : ∀ k (hk : k < l.length) (hk' : k < l'.length), l[k] = l'[k] := by
    intro k hk hk'
    obtain ⟨t, ht, he⟩ := hH k hk
    obtain ⟨t', ht', he'⟩ := hH' k hk'
    have e1 := slot_stable r (le_max_left H H') he
    have e2 := slot_stable r (le_max_right H H') he'
    rw [e1] at e2
    simp only [Prod.mk.injEq, Sum.inl.injEq] at e2
    rw [e2.1] at ht
    exact hread _ _ _ e2.2 ht ht'
  rcases le_total l.length l'.length with hl | hl
  · left
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [hl]) fun k hk hk2 ↦ ?_
    rw [List.getElem_take]
    exact key k hk (lt_of_lt_of_le hk hl)
  · right
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [hl]) fun k hk hk2 ↦ ?_
    rw [List.getElem_take]
    exact (key k (lt_of_lt_of_le hk hl) hk).symm

end Prefix

end
end MindFormal.A907OutputSupport
