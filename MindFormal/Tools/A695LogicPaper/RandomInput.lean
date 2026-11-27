import MindFormal.Tools.A695LogicPaper.DrawProgram
import MindFormal.Tools.A595Paper.ControlCompiler
import MindFormal.Tools.A595Paper.NorControl

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

/-- These phases are fixed independently of every program, table,
register count and number of random digits. -/
inductive State where
  | scan | back | turn | compute (q : NorState)
  deriving DecidableEq,Fintype

abbrev Symbol := Glyph State Cell

def transition : Transition State Cell
  | .scan,c => if c.atom=.instruction then some (.back,c,false) else some (.scan,c,true)
  | .back,c => if c.atom=.bank then some (.turn,c,true) else some (.back,c,false)
  | .turn,c => some (.compute .findInstruction,c,false)
  | .compute q,c => (norTable q c).map fun p ↦ (.compute p.1,p.2)

def table : View Symbol → Command Symbol := localTable transition

/-- Every random input has a positive unary register address, hence
the same stroke on its left and separator on its right. The sole marker
is removed by the actual bit write, directly at its destination register. -/
def drawView : View Symbol := fun i ↦
  if i=0 then ({atom := .stroke},.blank)
  else if i=1 then ({atom := .blank,candidate := true},.ready .scan)
  else ({atom := .separator},.blank)

def bitGlyph (b : Bool) : Symbol := ({atom := .bit b},.ready .scan)

def fill (c : Configuration State Cell) (b : Bool) : Configuration State Cell :=
  ⟨⟨Function.update c.tape.cells c.tape.head {atom := .bit b},c.tape.head⟩,.scan⟩

theorem canonical_draw (c : Configuration State Cell) (hq : c.control=.scan)
    (hl : c.tape.cells (c.tape.head-1)={atom := .stroke})
    (hc : c.tape.cells c.tape.head={atom := .blank,candidate := true})
    (hr : c.tape.cells (c.tape.head+1)={atom := .separator}) :
    c.pack.view=drawView := by
  funext i
  fin_cases i <;> simp [Configuration.pack,Tape.view,offset,drawView,hq,← sub_eq_add_neg,
    hl,hc,hr]

theorem literal_bit_write (c : Configuration State Cell) (hq : c.control=.scan)
    (b : Bool) : c.pack.apply (.write 1 (bitGlyph b))=(fill c b).pack := by
  apply tape_ext
  · funext z
    by_cases hz : z=c.tape.head
    · subst z
      simp [Tape.apply,Configuration.pack,fill,bitGlyph]
    · simp [Tape.apply,Configuration.pack,fill,bitGlyph,hz,hq]
  · rfl

/-- Unlike a plain computation trace, this relation also checks that
no ordinary phase can accidentally invoke Draw. The last state may be
the next canonical Draw request. -/
inductive OrdinaryRun : Tape Symbol → ℕ → Tape Symbol → Prop where
  | nil (s) : OrdinaryRun s 0 s
  | cons {s t u n} (ordinary : s.view≠drawView)
      (head : s.apply (table s.view)=t) (tail : OrdinaryRun t n u) :
      OrdinaryRun s (n+1) u

theorem OrdinaryRun.toLocal {s t : Tape Symbol} {n : ℕ} (h : OrdinaryRun s n t) :
    LocalRun table s n t := by
  induction h with
  | nil => exact .nil _
  | cons _ head _ ih => exact .cons head ih

theorem annotation_not_draw (s : Tape Symbol) (h : (s.view 1).2≠.ready .scan) :
    s.view≠drawView := fun he ↦ h (congrArg (fun v ↦ (v 1).2) he)

theorem pending_not_draw (c : Configuration State Cell) (q : State) (s : Cell)
    (right : Bool) : (pendingTape c s q s right).view≠drawView := by
  apply annotation_not_draw
  simp [pendingTape,decorate,Tape.view]

theorem arrival_not_draw (c : Configuration State Cell) (q : State) (s : Cell)
    (right : Bool) : (arrivalTape c q s right).view≠drawView := by
  apply annotation_not_draw
  have hn : c.tape.head+direction right≠c.tape.head := by simp
  simp [arrivalTape,pendingTape,decorate,Tape.apply,Tape.view,Ne.symm hn]

theorem landed_not_draw (c : Configuration State Cell) (q : State) (s : Cell)
    (right : Bool) : (landedTape c q s right).view≠drawView := by
  apply annotation_not_draw
  simp [landedTape,arrivalTape,pendingTape,decorate,Tape.apply,Tape.view,
    ← direction_def]

theorem cleared_not_draw (c : Configuration State Cell) (q : State) (s : Cell)
    (right : Bool) : (clearedTape c q s right).view≠drawView := by
  apply annotation_not_draw
  simp [clearedTape,Configuration.step,decorate,Tape.view]

theorem pending_ordinary (c : Configuration State Cell) (q : State) (s : Cell)
    (right : Bool) :
    OrdinaryRun (pendingTape c s q s right) 4 (c.step q s right).pack := by
  refine .cons (pending_not_draw c q s right) (t := arrivalTape c q s right) ?_
    (.cons (arrival_not_draw c q s right) (t := landedTape c q s right) ?_
      (.cons (landed_not_draw c q s right) (t := clearedTape c q s right) ?_
        (.cons (cleared_not_draw c q s right) ?_ (.nil _))))
  · rw [table,pending_arrive_command]
    rfl
  · rw [table,arrive_move_command]
    rfl
  · rw [table,landed_erase_command,landed_erase]
  · rw [table,cleared_ready_command,cleared_ready]

theorem readonly_ordinary (c : Configuration State Cell) (q : State) (right : Bool)
    (ho : c.pack.view≠drawView)
    (ht : transition c.control (c.tape.cells c.tape.head)=
      some (q,c.tape.cells c.tape.head,right)) :
    OrdinaryRun c.pack 5 (c.step q (c.tape.cells c.tape.head) right).pack := by
  refine .cons ho (t := pendingTape c (c.tape.cells c.tape.head) q
    (c.tape.cells c.tape.head) right) ?_ (pending_ordinary c q _ right)
  rw [table,ready_command transition c q _ right ht,ready_write]

theorem filled_not_draw (c : Configuration State Cell) (b : Bool) :
    (fill c b).pack.view≠drawView := by
  intro h
  have hh := congrArg (fun v ↦ (v 1).1.atom) h
  simp [fill,Configuration.pack,Tape.view,drawView] at hh

/-- One random input is written by one Draw command. The subsequent
ordinary scan is verified, including cleanup; it neither requests another
random integer nor skips an address-search step. -/
theorem draw_and_resume (c : Configuration State Cell) (b : Bool) :
    OrdinaryRun (fill c b).pack 5
      ((fill c b).step .scan {atom := .bit b} true).pack := by
  have hc : (fill c b).tape.cells (fill c b).tape.head={atom := .bit b} := by
    simp [fill]
  have ht : transition (fill c b).control ((fill c b).tape.cells (fill c b).tape.head)=
      some (.scan,(fill c b).tape.cells (fill c b).tape.head,true) := by
    simp [transition,fill]
  simpa only [hc] using readonly_ordinary (fill c b) .scan true (filled_not_draw c b) ht

/-- An ordinary scan move preserves the entire data cell and therefore
uses exactly five commands, independent of every previously drawn bit. -/
theorem compile_readonly (c : Configuration State Cell) (q : State) (right : Bool)
    (ht : transition c.control (c.tape.cells c.tape.head)=
      some (q,c.tape.cells c.tape.head,right)) :
    LocalRun table c.pack 5 (c.step q (c.tape.cells c.tape.head) right).pack := by
  refine .cons (t := pendingTape c (c.tape.cells c.tape.head) q
    (c.tape.cells c.tape.head) right) ?_ ?_
  · rw [table,ready_command transition c q _ right ht,ready_write]
  · exact pending_run transition c q _ right

theorem compute_transition (q q' : NorState) (c s : Cell) (right : Bool)
    (h : norTable q c=some (q',s,right)) :
    transition (.compute q) c=some (.compute q',s,right) := by
  simp only [transition,h,Option.map_some]

theorem compute_run {c d : Configuration NorState Cell} {n : ℕ}
    (h : MachineRun norTable c n d) :
    MachineRun transition (c.mapControl State.compute) n (d.mapControl State.compute) :=
  h.map_control State.compute (fun q c q' s right h ↦ compute_transition q q' c s right h)

theorem fixed_alphabet : Finite State ∧ Finite Symbol := ⟨inferInstance,inferInstance⟩

end MindFormal.A695LogicPaper.RandomInput
