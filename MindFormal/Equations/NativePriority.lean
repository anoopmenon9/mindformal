import MindFormal.Equations.NativeCore
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

/-- 02.12, IV/V: the eligible maximum with fixed label priority. -/
def NativeWinner {N : ℕ} (guard score : Fin N → ℝ) (i : Fin N) : Prop :=
  0 ≤ guard i ∧ (∀ j, 0 ≤ guard j → score j ≤ score i) ∧
    ∀ j, 0 ≤ guard j → score j = score i → i ≤ j

/-- 02.12: encode the selected finite-priority label, or the last element
of Fin(N+1) when no label qualifies. No winning label is a parameter. -/
def nativePriorityCode {N : ℕ} (guard score : Fin N → ℝ) : Fin (N+1) :=
  let eligible := Finset.univ.filter (fun i ↦ 0 ≤ guard i)
  if h : eligible.Nonempty then
    (Classical.choose (finite_priority_max eligible score h)).castSucc
  else Fin.last N

/-- 02.12, IV/V: the finite-priority code is either the deferral marker with
all guards negative, or an actual eligible maximum satisfying fixed priority.
The code is constructed from arbitrary real guard and score vectors. -/
theorem nativePriorityCode_spec {N : ℕ} (guard score : Fin N → ℝ) :
    (nativePriorityCode guard score = Fin.last N ∧ ∀ i, guard i < 0) ∨
      ∃ i, nativePriorityCode guard score = i.castSucc ∧ NativeWinner guard score i := by
  dsimp only [nativePriorityCode]
  split
  · rename_i h
    let i := Classical.choose (finite_priority_max _ score h)
    have hi := Classical.choose_spec (finite_priority_max _ score h)
    refine Or.inr ⟨i, rfl, ?_, ?_, ?_⟩
    · exact (Finset.mem_filter.mp hi.1).2
    · intro j hj
      exact hi.2.1 j (by simp [hj])
    · intro j hj he
      exact hi.2.2 j (by simp [hj]) he
  · rename_i h
    refine Or.inl ⟨rfl, fun i ↦ ?_⟩
    by_contra hi
    exact h ⟨i, by simp [le_of_not_gt hi]⟩

/-- 02.12: two finite-priority winners for the same arbitrary guard and
score vectors have the same label, including exact ties. This is an algebraic
selection theorem and has no probability, continuity or path premise. -/
theorem nativeWinner_unique {N : ℕ} {guard score : Fin N → ℝ} {i j : Fin N}
    (hi : NativeWinner guard score i) (hj : NativeWinner guard score j) : i = j := by
  have he : score i = score j := le_antisymm (hj.2.1 i hi.1) (hi.2.1 j hj.1)
  exact le_antisymm (hi.2.2 j hj.1 he.symm) (hj.2.2 i hi.1 he)

/-- 02.12: a specified label is the constructed priority code exactly when
it qualifies, maximizes the eligible scores and wins all fixed-priority ties.
The statement has no supplied winner, and covers the empty eligible set. -/
theorem nativePriorityCode_winner {N : ℕ} (guard score : Fin N → ℝ) (i : Fin N) :
    nativePriorityCode guard score = i.castSucc ↔ NativeWinner guard score i := by
  obtain ⟨he, hn⟩ | ⟨j, he, hj⟩ := nativePriorityCode_spec guard score
  · constructor
    · intro h
      have hv := congrArg Fin.val (he.symm.trans h)
      have := i.isLt
      simp only [Fin.val_last, Fin.val_castSucc] at hv
      omega
    · intro hi
      exact False.elim ((not_lt_of_ge hi.1) (hn i))
  · constructor
    · intro h
      have hji : j = i := Fin.ext (congrArg (fun k : Fin (N+1) ↦ k.val) (he.symm.trans h))
      simpa only [hji] using hj
    · intro hi
      rw [nativeWinner_unique hj hi] at he
      exact he

/-- 02.12: the constructed code is the deferral marker exactly when no
guard qualifies. The separate marker preserves finite-label typing even for
an empty candidate set, and no positive event-probability premise is imposed. -/
theorem nativePriorityCode_deferred {N : ℕ} (guard score : Fin N → ℝ) :
    nativePriorityCode guard score = Fin.last N ↔ ∀ i, guard i < 0 := by
  obtain ⟨he, hn⟩ | ⟨j, he, hj⟩ := nativePriorityCode_spec guard score
  · exact ⟨fun _ ↦ hn, fun _ ↦ he⟩
  · constructor
    · intro h
      have hv := congrArg Fin.val (he.symm.trans h)
      have := j.isLt
      simp only [Fin.val_last, Fin.val_castSucc] at hv
      omega
    · intro hn
      exact False.elim ((not_lt_of_ge hj.1) (hn j))

/-- 02.12, B3: the native priority/deferral code is Borel measurable jointly
in all finite guard and score values. It is derived by finite comparisons,
including the closed eligibility test and exact ties; no measurable selection
or selected-label measurability is supplied as a hypothesis. -/
theorem nativePriorityCode_measurable {N : ℕ} :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ nativePriorityCode p.1 p.2) := by
  apply measurable_to_countable'
  intro c
  by_cases hc : c.val < N
  · let i : Fin N := ⟨c, hc⟩
    have he : c = i.castSucc := Fin.ext rfl
    have hs : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ nativePriorityCode p.1 p.2) ⁻¹' {c} =
        {p | NativeWinner p.1 p.2 i} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, he,
        nativePriorityCode_winner]
    rw [hs]
    unfold NativeWinner
    measurability
  · have he : c = Fin.last N := Fin.ext (by have := c.isLt; simp only [Fin.val_last]; omega)
    have hs : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ nativePriorityCode p.1 p.2) ⁻¹' {c} =
        {p | ∀ i, p.1 i < 0} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, he,
        nativePriorityCode_deferred]
    rw [hs]
    measurability

end
end MindFormal
