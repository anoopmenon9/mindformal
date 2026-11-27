import MindFormal.Run.A699Shared.CutNativeClocks
import MindFormal.Run.A699Shared.StoppedInput
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- Appending the actual elapsed record to its strict preparatory record
computes the original outgoing history, including an onset mark exactly
once. This is the update used by the world, not a supplied update identity. -/
theorem cut_record_update {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) :
    joinHistory (τ ω) (actionPast (τ ω) (r.records (τ ω) ω a c).val)
      ((cutObserved r hτ).records H ω a c).val = (r.records (τ ω + H) ω a c).val := by
  rw [cut_native_records, strict_records_horizon r (τ ω) H ω a c]
  exact joinHistory_strict_onset (r.records (τ ω + H) ω a c).property (τ ω)

/-- The elapsed world's literal response program. It reattaches the
actual strict preparatory action record before evaluating the original
causal rule at calendar time τ+t. Original external randomness, and hence
all dependence of pending returns and new receipts, stays on the same sample. -/
def cutEmit (W : r.CausalReceipts) (τ : Ω → ℝ≥0) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) (ω : Ω) : GroupInput A N :=
  W.emit (τ ω + t) (fun a ↦ actionPast (τ ω + t)
    (joinHistory (τ ω) (actionPast (τ ω) (r.records (τ ω) ω a false).val) (h a))) ω

/-- The translated world still reads only strictly earlier elapsed
actions, for every proposed finite record; no future mark is exposed by
the append operation. -/
theorem cutEmit_causal (W : r.CausalReceipts) (τ : Ω → ℝ≥0) (t : ℝ≥0)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) (ω : Ω) :
    cutEmit r W τ t (fun a ↦ actionPast t (h a)) ω = cutEmit r W τ t h ω := by
  unfold cutEmit
  congr 1
  funext a
  exact joinHistory_past (τ ω) t _ _

/-- The constructed elapsed continuation satisfies the computed causal
world program, including every response to a pre-cut request. Its stream's
progressivity and local bounds were proved in `cutObserved`; no separate
successful-world or record-law premise is used here. -/
theorem cut_world_actual (W : r.CausalReceipts) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) (ω : Ω) :
    (cutObserved r hτ).input t ω = cutEmit r W τ t
      (fun a ↦ actionPast t ((cutObserved r hτ).records ⌈t⌉₊ ω a false).val) ω := by
  rw [cutEmit_causal]
  change r.input (τ ω + t) ω = _
  rw [W.actual]
  unfold cutEmit
  congr 1
  funext a
  rw [cut_record_update r hτ ⌈t⌉₊ ω a false]
  exact r.actionPast_horizon (Nat.le_ceil (τ ω + t))
    (add_le_add le_rfl (Nat.le_ceil t)) ω a

end
end MindFormal.A699Shared
