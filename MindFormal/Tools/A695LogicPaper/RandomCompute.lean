import MindFormal.Tools.A695LogicPaper.RandomExecution

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

theorem OrdinaryRun.append {s t u : Tape Symbol} {n m : ℕ}
    (h : OrdinaryRun s n t) (g : OrdinaryRun t m u) : OrdinaryRun s (n+m) u := by
  induction h with
  | nil => simpa only [Nat.zero_add] using g
  | cons ho he tail ih => simpa only [Nat.succ_add] using OrdinaryRun.cons ho he (ih g)

theorem pending_data_not_draw (c : Configuration State Cell) (data : Cell)
    (q : State) (s : Cell) (right : Bool) : (pendingTape c data q s right).view≠drawView := by
  apply annotation_not_draw
  simp [pendingTape,decorate,Tape.view]

/-- A changed cell costs six commands; an unchanged cell costs five.
Every micro-phase is checked to be ordinary, including data writeback. -/
theorem compile_ordinary_transition (c : Configuration State Cell)
    (q : State) (s : Cell) (right : Bool) (ho : c.pack.view≠drawView)
    (ht : transition c.control (c.tape.cells c.tape.head)=some (q,s,right)) :
    ∃ n,(n=5 ∨ n=6) ∧ OrdinaryRun c.pack n (c.step q s right).pack := by
  have hfirst : c.pack.apply (table c.pack.view)=
      pendingTape c (c.tape.cells c.tape.head) q s right := by
    rw [table,ready_command transition c q s right ht,ready_write]
  by_cases he : c.tape.cells c.tape.head=s
  · refine ⟨5,Or.inl rfl,.cons ho hfirst ?_⟩
    rw [he]
    exact pending_ordinary c q s right
  · refine ⟨6,Or.inr rfl,.cons ho hfirst
      (.cons (pending_data_not_draw c _ q s right) ?_ (pending_ordinary c q s right))⟩
    rw [table,pending_data_command transition c _ q s right he,pending_data_write]

theorem compute_not_draw (c : Configuration NorState Cell) :
    (c.mapControl State.compute).pack.view≠drawView := by
  apply annotation_not_draw
  simp [Configuration.pack,Configuration.mapControl,Tape.view]

/-- Every NOR-machine step remains in the computing control family.
The unbounded program and register counts do not add a single control state. -/
theorem compile_compute {c d : Configuration NorState Cell} {n : ℕ}
    (h : MachineRun norTable c n d) :
    ∃ j,5*n≤j ∧ j≤6*n ∧
      OrdinaryRun (c.mapControl State.compute).pack j (d.mapControl State.compute).pack := by
  induction h with
  | nil c => exact ⟨0,by simp,by simp,.nil _⟩
  | @cons c d q s right n ht tail ih =>
    obtain ⟨j,hjl,hju,hj⟩ := ih
    obtain ⟨k,hk,hh⟩ := compile_ordinary_transition (c.mapControl State.compute)
      (.compute q) s right (compute_not_draw c) (compute_transition _ _ _ _ _ ht)
    have hc : (c.mapControl State.compute).step (.compute q) s right=
        (c.step q s right).mapControl State.compute := rfl
    rw [hc] at hh
    refine ⟨k+j,?_,?_,hh.append hj⟩
    · rcases hk with rfl | rfl <;> omega
    · rcases hk with rfl | rfl <;> omega

/-- The halt/completion command is also charged and cannot request Draw. -/
theorem compile_compute_halt (c : Configuration NorState Cell)
    (hh : norTable c.control (c.tape.cells c.tape.head)=none) :
    OrdinaryRun (c.mapControl State.compute).pack 1 (doneTape (c.mapControl State.compute)) := by
  have ht : transition (c.mapControl State.compute).control
      ((c.mapControl State.compute).tape.cells (c.mapControl State.compute).tape.head)=none := by
    simp only [Configuration.mapControl,transition,hh,Option.map_none]
  have h := compile_halt transition (c.mapControl State.compute) ht
  have he : (c.mapControl State.compute).pack.apply (table (c.mapControl State.compute).pack.view)=
      doneTape (c.mapControl State.compute) := by
    cases h with
    | cons he tail => cases tail; exact he
  exact .cons (compute_not_draw c) he (.nil _)

end MindFormal.A695LogicPaper.RandomInput
