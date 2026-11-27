import MindFormal.Tools.A595Paper.CompareBound

set_option linter.style.header false

/-! Fixed control for the serial unary-register NOR interpreter.
The only control data are the first operand bit or the computed NOR bit.
Every variable address is compared on paper by `compareTable`.
The physical command table is obtained by `localTable norTable`.
-/
namespace MindFormal.A595Paper

inductive Access where
  | first
  | second (firstBit : Bool)
  | store (answer : Bool)
  | answer
  deriving DecidableEq, Fintype

inductive ReturnAction where
  | next (access : Access)
  | advance
  | report (answer : Bool)
  deriving DecidableEq, Fintype

inductive NorState where
  | findInstruction | activateFirst
  | toBank (access : Access)
  | nextCandidate (access : Access)
  | seekSource (access : Access)
  | compare (access : Access) (phase : CompareState)
  | rejectBack (access : Access)
  | readWrite (access : Access)
  | unmarkCandidate (action : ReturnAction)
  | returnSource (action : ReturnAction)
  | nextField (access : Access)
  | clearInstruction | advance | lastField
  | answerBank (answer : Bool)
  | answerTail (answer : Bool)
  | answerBit (answer : Bool)
  | answerKind
  | halt | failed
  deriving DecidableEq, Fintype

def afterSource : ReturnAction → NorState × Bool
  | .next a => (.nextField a, true)
  | .advance => (.clearInstruction, false)
  | .report b => (.answerBank b, false)

def accessReturn (access : Access) (bit : Bool) : ReturnAction :=
  match access with
  | .first => .next (.second bit)
  | .second first => .next (.store (!(first || bit)))
  | .store _ => .advance
  | .answer => .report bit

def norTable : Transition NorState Cell
  | .findInstruction, c =>
    if c.atom = .instruction then some (.activateFirst, {c with current := true}, true)
    else some (.findInstruction, c, true)
  | .activateFirst, c =>
    if c.atom = .field then some (.toBank .first, {c with source := true}, false)
    else some (.failed, c, true)
  | .toBank a, c =>
    if c.atom = .bank then some (.nextCandidate a, c, true) else some (.toBank a, c, false)
  | .nextCandidate a, c =>
    if c.atom = .register then some (.seekSource a, {c with candidate := true}, true)
    else if c.atom = .instruction then some (.failed, c, true)
    else some (.nextCandidate a, c, true)
  | .seekSource a, c =>
    if c.source then some (.compare a .scanA, c, true) else some (.seekSource a, c, true)
  | .compare a (.finish equal), c =>
    if equal then some (.readWrite a, c, false) else some (.rejectBack a, c, false)
  | .compare a phase, c =>
    (compareTable phase c).map fun (next, data, right) ↦ (.compare a next, data, right)
  | .rejectBack a, c =>
    if c.candidate then some (.nextCandidate a, {c with candidate := false}, true)
    else some (.rejectBack a, c, false)
  | .readWrite (.store bit), c =>
    some (.unmarkCandidate .advance, {c with atom := .bit bit}, false)
  | .readWrite a, c => match c.atom with
    | .bit bit => some (.unmarkCandidate (accessReturn a bit), c, false)
    | _ => some (.failed, c, true)
  | .unmarkCandidate action, c =>
    if c.candidate then some (.returnSource action, {c with candidate := false}, true)
    else some (.unmarkCandidate action, c, false)
  | .returnSource action, c =>
    if c.source then
      some ((afterSource action).1, {c with source := false}, (afterSource action).2)
    else some (.returnSource action, c, true)
  | .nextField a, c =>
    if c.atom = .field then some (.toBank a, {c with source := true}, false)
    else some (.nextField a, c, true)
  | .clearInstruction, c =>
    if c.current then some (.advance, {c with current := false}, true)
    else some (.clearInstruction, c, false)
  | .advance, c =>
    if c.atom = .instruction then some (.activateFirst, {c with current := true}, true)
    else if c.atom = .finish then some (.lastField, c, false)
    else some (.advance, c, true)
  | .lastField, c =>
    if c.atom = .field then some (.toBank .answer, {c with source := true}, false)
    else some (.lastField, c, false)
  | .answerBank bit, c =>
    if c.atom = .bank then some (.answerTail bit, c, false)
    else some (.answerBank bit, c, false)
  | .answerTail bit, _ => some (.answerBit bit, {atom := .blank}, false)
  | .answerBit bit, _ => some (.answerKind, {atom := .bit bit}, false)
  | .answerKind, _ => some (.halt, {atom := .report}, true)
  | .halt, _ => none
  | .failed, _ => none

def Configuration.mapControl {Q R A : Type*} (φ : Q → R) (c : Configuration Q A) :
    Configuration R A := ⟨c.tape, φ c.control⟩

theorem MachineRun.map_control {Q R A : Type*} {δ : Transition Q A} {ε : Transition R A}
    (φ : Q → R)
    (hδ : ∀ q c q' s right, δ q c = some (q', s, right) →
      ε (φ q) c = some (φ q', s, right))
    {c d : Configuration Q A} {n : ℕ} (h : MachineRun δ c n d) :
    MachineRun ε (c.mapControl φ) n (d.mapControl φ) := by
  induction h with
  | nil c => exact .nil _
  | cons ht hr ih => exact .cons (hδ _ _ _ _ _ ht) ih

theorem nor_compare_transition (access : Access) (q : CompareState) (c : Cell)
    (q' : CompareState) (s : Cell) (right : Bool)
    (h : compareTable q c = some (q', s, right)) :
    norTable (.compare access q) c = some (.compare access q', s, right) := by
  cases q <;> simp only [norTable] <;> try { rw [h]; rfl }
  simp [compareTable] at h

theorem nor_compare_correct {f : ℤ → Cell} {a b : ℤ} {na nb L : ℕ}
    (hf : CompareFields f a b na nb) (hb : 0 ≤ b) (hL : a + na + 2 ≤ L)
    (access : Access) :
    ∃ n, n ≤ 8 * (L + 1)^2 ∧
      MachineRun norTable ⟨⟨f, a + 1⟩, .compare access .scanA⟩ n
        ⟨⟨f, b + nb + 2⟩, .compare access (.finish (decide (na = nb)))⟩ := by
  obtain ⟨n, hn, run⟩ := compare_correct hf hb hL
  exact ⟨n, hn, run.map_control (NorState.compare access) (nor_compare_transition access)⟩

end MindFormal.A595Paper
