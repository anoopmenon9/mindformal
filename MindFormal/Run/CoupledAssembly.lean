import MindFormal.Run.CoupledTermination
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- 02.12: the empty typed history, before resolving any initial hits. -/
def emptyHistory (C : Type*) : FiniteActionHistory C :=
  ⟨fun _ ↦ emptyActionSlot C, ⟨0, fun _ _ ↦ rfl⟩⟩

/-- 02.12: the empty finite history is chronological for any label type.
No initial sign restriction on event guards is needed in the subsequent
constant-amplitude construction; qualifying initial hits are resolved by step. -/
theorem emptyHistory_valid (C : Type*) : ChronologicalHistory (emptyHistory C) := by
  simp [ChronologicalHistory, emptyHistory, emptyActionSlot]

/-- 02.12: the merged initial state has empty records and both clocks at
zero. All record-prefix invariants hold before its possible zero-time hits. -/
def CoupledFlow.initial {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) : CoupledPrefix F where
  history := fun _ ↦ ⟨emptyHistory (Fin N), emptyHistory_valid _⟩
  count := fun _ ↦ 0
  time := ⟨0, le_rfl, F.horizon_nonneg⟩
  records_eq := by
    intro c
    apply Subtype.ext
    funext k
    simp [emptyHistory, nativePrefixHistory, historyTake]
  occupied := by intro c k hk; omega
  accepted_le := by intro c k hk; omega
  next_ge := by
    intro c t i he
    have h := native_event_time_lower (F.schedule
      (fun _ ↦ ⟨emptyHistory (Fin N), emptyHistory_valid _⟩) c) 0 t i he
    simpa using h

/-- 02.12: resolve simultaneous initial hits at zero before time-advancing
steps. If the empty prefix has no zero-time switch, it is already settled.
This permits initially qualified guards without a zero-length ordinary step. -/
def CoupledFlow.initialized {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) : CoupledPrefix F :=
  if F.initial.nextValue = 0 then F.initial.step else F.initial

/-- 02.12: the merged state after n strictly advancing steps, following
the separate zero-time initialization. -/
def CoupledFlow.iterate {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (n : ℕ) : CoupledPrefix F :=
  (CoupledPrefix.step^[n]) F.initialized

/-- 02.12: finite merged induction constructs its own two native records.
Under the full CoupledFlow assumptions (nonnegative H, finite labels, positive
pauses, continuous guards and prescribed paths, strict-past solver causality),
some positive finite iteration reaches H, has BOTH full native histories, and
obeys the two refractory count caps. No run/record consistency or termination
is an input. The physical constant-additive solver instantiates these premises. -/
theorem coupled_assembly {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) :
    ∃ n : ℕ, 0 < n ∧ n ≤ F.initialized.budget + 1 ∧
      let P := F.iterate n
      (P.time : ℝ) = H ∧
      (∀ c, (P.history c).val = nativeActionHistory (F.schedule P.history c)) ∧
      (∀ c, P.count c ≤ ⌊H / F.pause c⌋₊ + 1) := by
  obtain ⟨n, hn, hnb, ht, he⟩ := coupled_termination F.initialized
  refine ⟨n, hn, hnb, ht, ?_, fun c ↦ coupled_count_bound (F.iterate n) c⟩
  intro c
  exact ((F.iterate n).records_eq c).trans
    (nativePrefixHistory_complete _ _ (he c))

end
end MindFormal
