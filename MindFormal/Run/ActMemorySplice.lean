import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.HistorySplice
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- Joining appends exactly the occupied prefix lengths, even for an
empty prefix or future. No native event or restart assertion is a premise. -/
theorem nextIndex_joinHistory {C : Type*} (c : ℝ) (past future : FiniteActionHistory C) :
    nextIndex (joinHistory c past future) = nextIndex past + nextIndex future := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · simp only [joinHistory, show ¬nextIndex past + nextIndex future < nextIndex past by omega,
      ite_false, Nat.add_sub_cancel_left]
    simp [shiftActionSlot, nextIndex_empty, emptyActionSlot]
  · intro k hk he
    by_cases hp : k < nextIndex past
    · exact nextIndex_minimal past hp (by simpa only [joinHistory, hp, ite_true] using he)
    · have hf := nextIndex_minimal future (show k - nextIndex past < nextIndex future by omega)
      simp only [joinHistory, hp, ite_false] at he
      cases hs : (future.val (k - nextIndex past)).2 with
      | inl i => simp [shiftActionSlot, hs] at he
      | inr u => cases u; exact hf hs

/-- The decoded batch's sum is the sum over its actual occupied slots. -/
theorem historyTimes_sum_eq {C : Type*} (h : FiniteActionHistory C) :
    (historyTimes h).sum = ∑ k ∈ Finset.range (nextIndex h), (h.val k).1 := by
  have he (n : ℕ) : ((List.range n).map (fun k ↦ (h.val k).1)).sum =
      ∑ k ∈ Finset.range n, (h.val k).1 := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
  exact he _

/-- Exact time sum of the joined record. This proves that the world
memory's batch algebra applies to the same finite records as the solver. -/
theorem historyTimes_join_sum {C : Type*} (c : ℝ) (past future : FiniteActionHistory C) :
    (historyTimes (joinHistory c past future)).sum =
      (historyTimes past).sum + (nextIndex future : ℝ) * c + (historyTimes future).sum := by
  rw [historyTimes_sum_eq, nextIndex_joinHistory, Finset.sum_range_add]
  have hp : (∑ k ∈ Finset.range (nextIndex past),
      ((joinHistory c past future).val k).1) = (historyTimes past).sum := by
    rw [historyTimes_sum_eq]
    apply Finset.sum_congr rfl
    intro k hk
    simp [joinHistory, Finset.mem_range.mp hk]
  have hf : (∑ k ∈ Finset.range (nextIndex future),
      ((joinHistory c past future).val (nextIndex past + k)).1) =
      (nextIndex future : ℝ) * c + (historyTimes future).sum := by
    calc
      _ = ∑ k ∈ Finset.range (nextIndex future), (c + (future.val k).1) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hm := nextIndex_minimal future (Finset.mem_range.mp hk)
        simp only [joinHistory, show ¬nextIndex past + k < nextIndex past by omega,
          ite_false, Nat.add_sub_cancel_left]
        cases hs : (future.val k).2 with
        | inl i => simp [shiftActionSlot, hs]
        | inr u => cases u; exact False.elim (hm hs)
      _ = _ := by simp [Finset.sum_add_distrib, historyTimes_sum_eq]
  rw [hp, hf]
  ring

/-- The concrete memory update composes on the solver's actual joined
history representation. No independently supplied memory splice is used. -/
theorem groupActMemory_join [Fintype A] {N : A → ℕ}
    (m : ℝ × ℝ) (c t z w : ℝ)
    (past future : (a : A) → FiniteActionHistory (Fin (N a))) :
    groupActMemory m (c + t) (z + w) (fun a ↦ joinHistory c (past a) (future a)) =
      groupActMemory (groupActMemory m c z past) t w future := by
  apply Prod.ext <;>
    simp only [groupActMemory, nextIndex_joinHistory, Nat.cast_add, historyTimes_join_sum,
      mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul] <;>
    ring_nf

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- On joined records the entire input program is determined by the
updated two-coordinate memory, fresh source increments and future acts.
This is the world's formula, before the separate original-run/current-state
identification. A physical cut's strict-past convention remains explicit. -/
theorem integratedActWorld_program_join
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (initial : ℝ × ℝ)
    (m : ℝ × ℝ) (w : J ⊕ Unit → C(ℝ≥0, ℝ)) (c t : ℝ≥0)
    (past future : (a : A) → FiniteActionHistory (Fin (N a))) :
    (integratedActWorld I G privateSource joint initial).program m w (c + t)
      (fun a ↦ joinHistory c (past a) (future a)) =
      (integratedActWorld I G privateSource joint initial).program
        (groupActMemory m c (w (.inr ()) c) past)
        (fun j ↦ SourceReplay.shifted c (w j)) t future := by
  funext a i
  change (if i ∈ (I a).sensed then 2 + Real.sin
      (groupActMemory m (Real.toNNReal ((c : ℝ) + t))
        ((SourceReplay.stopped (Real.toNNReal ((c : ℝ) + t)) (w (.inr ())))
          (Real.toNNReal ((c : ℝ) + t)))
        (fun b ↦ joinHistory c (past b) (future b))).1 else 0) = _
  have hct : Real.toNNReal ((c : ℝ) + t) = c + t := by
    rw [← NNReal.coe_add, Real.toNNReal_coe]
  simp only [hct, Real.toNNReal_coe, GroupEquationWorld.program,
    integratedActWorld, SourceReplay.stopped, SourceReplay.shifted,
    ContinuousMap.coe_mk, min_self, NNReal.coe_add]
  have h := groupActMemory_join m (c : ℝ) (t : ℝ) (w (.inr ()) c)
    (w (.inr ()) (c + t) - w (.inr ()) c) past future
  rw [add_sub_cancel] at h
  rw [h]

end
end MindFormal
