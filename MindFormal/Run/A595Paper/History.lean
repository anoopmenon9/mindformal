import MindFormal.Run.A595Paper.World
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false

/-! The paper reads precisely the actual outputs strictly before the read.
Between a native act and its next release its received prefix is constant,
including at the release endpoint. No future command is supplied to the world. -/
namespace MindFormal.A595Paper
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped NNReal

variable {Γ : Type*} {N : ℕ}

theorem native_past_after {g v : ℝ → Fin N → ℝ} {H p a t : ℝ}
    (s : NativeSchedule g v H p) (k : ℕ) (i : Fin N)
    (he : (s.search k).event = some (a, i)) (hat : a < t) (ht : t ≤ a + p) :
    actionPast t (nativeActionHistory s) = nativePrefixHistory s (k + 1) := by
  apply Subtype.ext
  funext j
  by_cases hj : j < k + 1
  · cases hq : (s.search j).event with
    | none =>
      have hh := native_terminal_after s j k (by omega) hq
      rw [he] at hh
      contradiction
    | some q =>
      have hqt : q.1 < t := by
        by_cases hjk : j = k
        · subst j
          have hh := Option.some.inj (hq.symm.trans he)
          simpa only [hh] using hat
        · have hsep := native_event_separated s (by omega : j < k) hq he
          linarith [s.positive_pause]
      simp [actionPast, nativeActionHistory, hq, nativePrefixHistory, historyTake,
        Nat.lt_succ_iff.mp hj, hqt]
  · cases hq : (s.search j).event with
    | none => simp [actionPast, nativeActionHistory, hq, nativePrefixHistory, historyTake]
    | some q =>
      have hsep := native_event_separated s (by omega : k < j) he hq
      have hqt : ¬ q.1 < t := not_lt_of_ge (ht.trans hsep)
      simp [actionPast, nativeActionHistory, hq, nativePrefixHistory, historyTake,
        show ¬ j ≤ k by omega, hqt]

theorem historyState_prefix {g v : ℝ → Fin N → ℝ} {H p : ℝ}
    (s : NativeSchedule g v H p) (k : ℕ) (labels : Fin k → Fin N) (times : Fin k → ℝ)
    (he : ∀ j : Fin k, (s.search j.val).event = some (times j, labels j))
    (initial : Tape Γ) (decode : Fin N → Command Γ) :
    historyState initial decode (nativePrefixHistory s k) =
      labelsState initial decode (fun j ↦ .inl (labels j)) := by
  let : DecidableEq (Fin N) := fun a b ↦ Classical.propDecidable (a = b)
  have hn : RetainedClock.nextIndex (nativePrefixHistory s k) = k := by
    apply (Nat.find_eq_iff _).mpr
    constructor
    · simp [nativePrefixHistory, historyTake, emptyActionSlot]
    · intro j hj
      simp [nativePrefixHistory, historyTake, hj, nativeActionHistory, he ⟨j, hj⟩]
  unfold historyState
  rw [hn]
  congr 1
  funext j
  simp [prefixLabels, nativePrefixHistory, historyTake, j.isLt, nativeActionHistory, he j]

theorem labelsState_succ (initial : Tape Γ) (decode : Fin N → Command Γ)
    {k : ℕ} (labels : Fin (k + 1) → Fin N ⊕ Unit) :
    labelsState initial decode labels = receive decode
      (labelsState initial decode (fun j ↦ labels j.castSucc)) (labels (Fin.last k)) := by
  unfold labelsState
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_concat]

variable {n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem own_native_history (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (c : Bool) :
    ((G.toFinite H).coupledHistory c).val = nativeActionHistory (G.native H c) := by
  rw [(physical_coupled_solution (G.toFinite H)).2 c]
  apply Subtype.ext
  funext j
  change (match G.finiteEvent H c j with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1, Sum.inl p.2)) = _
  rw [← physicalGlobal_native_event]
  rfl

theorem input_native_history (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    G.input t = G.read t (actionPast t (nativeActionHistory (G.native H false))) := by
  rw [physicalGlobal_input_eq G H t ht]
  change G.read (max t 0) (actionPast (max t 0) ((G.toFinite H).coupledHistory false).val) = _
  rw [max_eq_left ht.1, own_native_history]

theorem input_after_act (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (k : ℕ) (a t : ℝ) (i : Fin N) (ht : t ∈ Icc 0 (H : ℝ))
    (he : ((G.native H false).search k).event = some (a, i))
    (hat : a < t) (hrelease : t ≤ a + G.pause false) :
    G.input t = G.read t (nativePrefixHistory (G.native H false) (k + 1)) := by
  rw [input_native_history G H t ht, native_past_after _ k i he hat hrelease]

end
end MindFormal.A595Paper
