import Mathlib.Computability.TuringMachine.ToPartrec
import MindFormal.Tools.A595Paper.ControlCompiler

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms.TapeMachine
noncomputable section
open A595Paper Turing

variable {A Q : Type*} [Inhabited A] [Inhabited Q]
variable (M : TM0.Machine A Q) (S : Finset Q) (hS : TM0.Supports M S)

abbrev Control := S × Bool

def transition : Transition (Control S) A := fun q a ↦
  if q.2 then some ((q.1, false), a, false)
  else match he : M q.1.val a with
  | none => none
  | some (q', .move .left) => some ((⟨q', hS.2 he q.1.property⟩, false), a, false)
  | some (q', .move .right) => some ((⟨q', hS.2 he q.1.property⟩, false), a, true)
  | some (q', .write b) => some ((⟨q', hS.2 he q.1.property⟩, true), b, true)

def embed (c : TM0.Cfg A Q) (hc : c.q ∈ S) (h : ℤ) : Configuration (Control S) A :=
  ⟨⟨fun z ↦ c.Tape.nth (z - h), h⟩, (⟨c.q, hc⟩, false)⟩

omit [Inhabited Q] in
theorem embed_scanned (c : TM0.Cfg A Q) (hc : c.q ∈ S) (h : ℤ) :
    (embed S c hc h).tape.cells (embed S c hc h).tape.head = c.Tape.head := by
  simp [embed]

omit [Inhabited Q] in
theorem embed_move (c : TM0.Cfg A Q) (hc : c.q ∈ S) (q : S) (h : ℤ) (r : Bool) :
    (embed S c hc h).step (q, false) c.Tape.head r =
      embed S ⟨q.val, c.Tape.move (if r then .right else .left)⟩ q.property
        (h + direction r) := by
  cases r <;> apply congrArg (fun t ↦ Configuration.mk t (q, false))
  all_goals
    apply tape_ext
    · funext z
      simp only [embed,
        direction, Bool.false_eq_true, ↓reduceIte, Turing.Tape.move_left_nth,
        Turing.Tape.move_right_nth]
      by_cases hz : z = h
      · subst z; simp
      · rw [Function.update_of_ne hz]
        congr 1; omega
    · rfl

omit [Inhabited Q] in
theorem embed_write_return (c : TM0.Cfg A Q) (hc : c.q ∈ S) (q : S) (h : ℤ) (b : A) :
    let first := (embed S c hc h).step (q, true) b true
    first.step (q, false) (first.tape.cells first.tape.head) false =
      embed S ⟨q.val, c.Tape.write b⟩ q.property h := by
  apply congrArg (fun t ↦ Configuration.mk t (q, false))
  apply tape_ext
  · funext z
    simp only [Configuration.step, Function.update_eq_self]
    simp only [embed, Turing.Tape.write_nth]
    by_cases hz : z = h
    · subst z; simp
    · simp [hz, sub_eq_zero]
  · simp [Configuration.step, embed, direction]

theorem compile_step {c d : TM0.Cfg A Q} (hc : c.q ∈ S) (h : ℤ)
    (he : TM0.step M c = some d) :
    ∃ hd : d.q ∈ S, ∃ h' : ℤ, ∃ n : ℕ, (n = 1 ∨ n = 2) ∧
      MachineRun (transition M S hS) (embed S c hc h) n (embed S d hd h') := by
  obtain ⟨⟨q, action⟩, hm, hd⟩ := Option.map_eq_some_iff.mp he
  have hq : q ∈ S := hS.2 hm hc
  cases action with
  | move dir =>
    cases dir with
    | left =>
      subst d
      refine ⟨hq, h + direction false, 1, Or.inl rfl, ?_⟩
      have ht : transition M S hS (embed S c hc h).control
          ((embed S c hc h).tape.cells (embed S c hc h).tape.head) =
          some ((⟨q, hq⟩, false), c.Tape.head, false) := by
        rw [embed_scanned]
        dsimp only [embed]
        simp only [transition, Bool.false_eq_true, ↓reduceIte]
        split <;> simp_all
      simpa only [embed_move, Bool.false_eq_true, ↓reduceIte] using
        MachineRun.cons ht (MachineRun.nil _)
    | right =>
      subst d
      refine ⟨hq, h + direction true, 1, Or.inl rfl, ?_⟩
      have ht : transition M S hS (embed S c hc h).control
          ((embed S c hc h).tape.cells (embed S c hc h).tape.head) =
          some ((⟨q, hq⟩, false), c.Tape.head, true) := by
        rw [embed_scanned]
        dsimp only [embed]
        simp only [transition, Bool.false_eq_true, ↓reduceIte]
        split <;> simp_all
      simpa only [embed_move, ↓reduceIte] using MachineRun.cons ht (MachineRun.nil _)
  | write b =>
    subst d
    refine ⟨hq, h, 2, Or.inr rfl, ?_⟩
    have ht : transition M S hS (embed S c hc h).control
        ((embed S c hc h).tape.cells (embed S c hc h).tape.head) =
        some ((⟨q, hq⟩, true), b, true) := by
      rw [embed_scanned]
      dsimp only [embed]
      simp only [transition, Bool.false_eq_true, ↓reduceIte]
      split <;> simp_all
    have hn : transition M S hS
        ((embed S c hc h).step (⟨q, hq⟩, true) b true).control
        (((embed S c hc h).step (⟨q, hq⟩, true) b true).tape.cells
          ((embed S c hc h).step (⟨q, hq⟩, true) b true).tape.head) =
        some ((⟨q, hq⟩, false),
          ((embed S c hc h).step (⟨q, hq⟩, true) b true).tape.cells
            ((embed S c hc h).step (⟨q, hq⟩, true) b true).tape.head, false) := rfl
    simpa only [embed_write_return] using
      MachineRun.cons ht (MachineRun.cons hn (MachineRun.nil _))

theorem machineRun_append {R A : Type*} (δ : Transition R A)
    {a b c : Configuration R A} {m n : ℕ} (h : MachineRun δ a m b) (k : MachineRun δ b n c) :
    MachineRun δ a (m + n) c := by
  induction h with
  | nil => simpa using k
  | cons ht _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      MachineRun.cons ht (ih k)

theorem compile_reaches {c d : TM0.Cfg A Q} (hc : c.q ∈ S) (h : ℤ)
    (he : StateTransition.Reaches (TM0.step M) c d) :
    ∃ hd : d.q ∈ S, ∃ h' : ℤ, ∃ n, MachineRun (transition M S hS)
      (embed S c hc h) n (embed S d hd h') := by
  induction he using Relation.ReflTransGen.head_induction_on generalizing h with
  | refl => exact ⟨hc, h, 0, .nil _⟩
  | @head c b hcb _ ih =>
    obtain ⟨hb, h', n, _, hn⟩ := compile_step M S hS hc h hcb
    obtain ⟨hd, h'', m, hm⟩ := ih hb h'
    exact ⟨hd, h'', n + m, machineRun_append _ hn hm⟩

theorem embed_halt (c : TM0.Cfg A Q) (hc : c.q ∈ S) (h : ℤ)
    (he : TM0.step M c = none) :
    transition M S hS (embed S c hc h).control
      ((embed S c hc h).tape.cells (embed S c hc h).tape.head) = none := by
  have hm : M c.q c.Tape.head = none := by
    simpa only [TM0.step, Option.map_eq_none_iff] using he
  rw [embed_scanned]
  dsimp only [embed]
  simp only [transition, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

end
end MindFormal.A630PaperPrograms.TapeMachine
