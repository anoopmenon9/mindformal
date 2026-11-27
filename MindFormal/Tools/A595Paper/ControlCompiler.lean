import MindFormal.Tools.A595Paper.ControlPhases

set_option linter.style.header false

/-! Exact five/six-command compilation, including cleanup of the old
annotation. The transition table is fixed for all input tapes. -/
namespace MindFormal.A595Paper

variable {Q A : Type*} [DecidableEq Q] [DecidableEq A]

theorem pending_run (δ : Transition Q A) (c : Configuration Q A)
    (q : Q) (s : A) (right : Bool) :
    LocalRun (localTable δ) (pendingTape c s q s right) 4 (c.step q s right).pack := by
  refine .cons (t := arrivalTape c q s right) ?_
    (.cons (t := landedTape c q s right) ?_
      (.cons (t := clearedTape c q s right) ?_ (.cons ?_ (.nil _))))
  · rw [pending_arrive_command]
    rfl
  · rw [arrive_move_command]
    rfl
  · rw [landed_erase_command, landed_erase]
  · rw [cleared_ready_command, cleared_ready]

theorem compile_transition (δ : Transition Q A) (c : Configuration Q A)
    (q : Q) (s : A) (right : Bool)
    (hδ : δ c.control (c.tape.cells c.tape.head) = some (q, s, right)) :
    ∃ n, (n = 5 ∨ n = 6) ∧
      LocalRun (localTable δ) c.pack n (c.step q s right).pack := by
  have hfirst : c.pack.apply (localTable δ c.pack.view) =
      pendingTape c (c.tape.cells c.tape.head) q s right := by
    rw [ready_command δ c q s right hδ, ready_write]
  by_cases he : c.tape.cells c.tape.head = s
  · refine ⟨5, Or.inl rfl, .cons hfirst ?_⟩
    rw [he]
    exact pending_run δ c q s right
  · refine ⟨6, Or.inr rfl, .cons hfirst (.cons ?_ (pending_run δ c q s right))⟩
    rw [pending_data_command δ c _ q s right he, pending_data_write]

inductive MachineRun (δ : Transition Q A) :
    Configuration Q A → ℕ → Configuration Q A → Prop where
  | nil (c) : MachineRun δ c 0 c
  | cons {c d q s right n}
      (transition : δ c.control (c.tape.cells c.tape.head) = some (q, s, right))
      (rest : MachineRun δ (c.step q s right) n d) : MachineRun δ c (n + 1) d

theorem compile_run (δ : Transition Q A) {c d : Configuration Q A} {n : ℕ}
    (h : MachineRun δ c n d) :
    ∃ j, 5 * n ≤ j ∧ j ≤ 6 * n ∧ LocalRun (localTable δ) c.pack j d.pack := by
  induction h with
  | nil c => exact ⟨0, by simp, by simp, .nil _⟩
  | @cons c d q s right n hδ hr ih =>
    obtain ⟨j, hjl, hju, hj⟩ := ih
    obtain ⟨k, hk, hc⟩ := compile_transition δ c q s right hδ
    exact ⟨k + j, by rcases hk with rfl | rfl <;> omega,
      by rcases hk with rfl | rfl <;> omega, hc.append hj⟩

def doneTape (c : Configuration Q A) : Tape (Glyph Q A) := decorate c.tape .done

theorem compile_halt (δ : Transition Q A) (c : Configuration Q A)
    (hh : δ c.control (c.tape.cells c.tape.head) = none) :
    LocalRun (localTable δ) c.pack 1 (doneTape c) := by
  refine .cons ?_ (.nil _)
  have hc : localTable δ c.pack.view = .write 1 (c.tape.cells c.tape.head, .done) := by
    simp [localTable, Configuration.pack, Tape.view, hh]
  rw [hc]
  apply tape_ext
  · funext z
    by_cases hz : z = c.tape.head
    · subst z
      simp [Tape.apply, Configuration.pack, doneTape, decorate]
    · simp [Tape.apply, Configuration.pack, doneTape, decorate, hz]
  · rfl

/-- Completion is charged as a separate primitive. Prepared initialization
is charged by the caller, giving the printed `6 * transitions + 2` cap. -/
theorem compile_complete (δ : Transition Q A) {c d : Configuration Q A} {n : ℕ}
    (h : MachineRun δ c n d) (hh : δ d.control (d.tape.cells d.tape.head) = none) :
    ∃ j, j + 1 ≤ 6 * n + 2 ∧ LocalRun (localTable δ) c.pack j (doneTape d) := by
  obtain ⟨j, _, hju, hj⟩ := compile_run δ h
  exact ⟨j + 1, by omega, hj.append (compile_halt δ d hh)⟩

end MindFormal.A595Paper
