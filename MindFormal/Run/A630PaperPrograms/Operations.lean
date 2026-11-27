import MindFormal.Run.A595Paper.CompiledControl

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open A595Paper
open scoped NNReal

variable {Γ : Type*} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def nativePaper (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (initial : Tape Γ) (decode : Fin N → Command Γ) (k : ℕ) : Tape Γ :=
  historyState initial decode (nativePrefixHistory (G.native H false) k)

/-- A primitive certificate names its actual native race, the elementary
motor effect prescribed by its current local view, its complete entering
and exiting state, and both retained records. The world only applies
that literal effect. Neither a future successful word nor a remote fetch
is an argument of the operation. -/
def OperationCertificate (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (initial : Tape Γ) (decode : Fin N → Command Γ)
    (start : Command Γ) (table : View Γ → Command Γ)
    (enter exit : MindState (Fin N) n T Λ →
      FiniteActionHistory (Fin N) → FiniteActionHistory (Fin N) → Prop) (k : ℕ) : Prop :=
  ∃ t : ℝ, ∃ i : Fin N,
    ((G.native H false).search k).event = some (t, i) ∧
    decode i = (if k = 0 then start else table (nativePaper G H initial decode k).view) ∧
    enter (G.state ((G.native H false).release k))
      (actionPast ((G.native H false).release k) (nativeActionHistory (G.native H true)))
      (nativePrefixHistory (G.native H false) k) ∧
    exit (G.state t) (actionPast t (nativeActionHistory (G.native H true)))
      (nativePrefixHistory (G.native H false) (k + 1))

theorem nativePaper_next (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (initial : Tape Γ) (decode : Fin N → Command Γ)
    (k : ℕ) (times : Fin (k + 1) → ℝ) (labels : Fin (k + 1) → Fin N)
    (he : ∀ j : Fin (k + 1), ((G.native H false).search j.val).event =
      some (times j, labels j)) :
    nativePaper G H initial decode (k + 1) =
      (nativePaper G H initial decode k).apply (decode (labels (Fin.last k))) := by
  unfold nativePaper
  rw [historyState_prefix (G.native H false) (k + 1) labels times he,
    labelsState_succ]
  rw [historyState_prefix (G.native H false) k (fun j ↦ labels j.castSucc)
    (fun j ↦ times j.castSucc) (fun j ↦ he j.castSucc)]
  rfl

/-- The literal paper fold of the actual native outputs, rather than
an externally executed word, realizes the local-table invariant. -/
theorem certified_paper (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (initial : Tape Γ) (decode : Fin N → Command Γ)
    (start : Command Γ) (table : View Γ → Command Γ)
    (enter exit : MindState (Fin N) n T Λ →
      FiniteActionHistory (Fin N) → FiniteActionHistory (Fin N) → Prop)
    (count : ℕ)
    (cert : ∀ k ≤ count, OperationCertificate G H initial decode start table enter exit k) :
    nativePaper G H initial decode (count + 1) = controlledTape initial start table count := by
  choose times labels events commands _ _ using cert
  have hstep (k : ℕ) (hk : k ≤ count) :
      nativePaper G H initial decode (k + 1) =
        (nativePaper G H initial decode k).apply
          (if k = 0 then start else table (nativePaper G H initial decode k).view) := by
    have h := nativePaper_next G H initial decode k
      (fun j ↦ times j (by omega)) (fun j ↦ labels j (by omega))
      (fun j ↦ events j (by omega))
    change nativePaper G H initial decode (k + 1) =
      (nativePaper G H initial decode k).apply (decode (labels k hk)) at h
    rw [commands k hk] at h
    exact h
  have hzero : nativePaper G H initial decode 0 = initial := by
    have h := historyState_prefix (G.native H false) 0 Fin.elim0 Fin.elim0
      (fun j ↦ j.elim0) initial decode
    simpa only [nativePaper, labelsState, List.ofFn_zero, List.foldl_nil] using h
  have hind (k : ℕ) (hk : k ≤ count) :
      nativePaper G H initial decode (k + 1) = controlledTape initial start table k := by
    induction k with
    | zero => simpa only [hzero, ite_true, controlledTape] using hstep 0 (by omega)
    | succ k ih =>
      rw [hstep (k + 1) hk, ite_eq_right (by omega), ih (by omega)]
      rfl
  exact hind count le_rfl

end
end MindFormal.A630PaperPrograms
