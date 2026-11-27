import MindFormal.Tools.A705SupportPrograms.NorCompile

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 4: any deterministic Turing machine with finite control and tape alphabets, its
transition table encoded in one-hot bits and compiled into NOR, and the generic record interface
that loads the control and scanned-symbol bits, stores each returned bit in its instruction's
register, and at the end of a circuit copies the returned control and symbol bits and moves the
head. The interface evaluates no gate; on the reference returned bits it holds, after `s` circuits,
the machine's `s`-th configuration. -/
namespace MindFormal.A705SupportPrograms
noncomputable section

/-- A head move. -/
inductive Move
  | left
  | right
  | stay

def Move.shift : Move → ℤ
  | .left => -1
  | .right => 1
  | .stay => 0

/-- The move written by a halt bit and a direction bit. -/
def Move.ofBits (h d : Bool) : Move := if h then .stay else if d then .right else .left

def Move.haltBit : Move → Bool
  | .stay => true
  | _ => false

def Move.dirBit : Move → Bool
  | .right => true
  | _ => false

theorem Move.ofBits_bits (mv : Move) : Move.ofBits mv.haltBit mv.dirBit = mv := by
  cases mv <;> rfl

theorem Move.shift_abs (mv : Move) : |mv.shift| ≤ 1 := by
  cases mv <;> simp [Move.shift]

/-- A deterministic Turing machine: finite control `Q`, finite tape alphabet `Γ`, and a total
transition giving the next control, the written symbol and the move. -/
structure Machine (Q Γ : Type*) where
  δ : Q → Γ → Q × Γ × Move

/-- A machine configuration: control, tape and head. -/
structure Machine.Config (Q Γ : Type*) where
  q : Q
  tape : ℤ → Γ
  head : ℤ

variable {Q Γ : Type*}

/-- One machine step. -/
def Machine.step (M : Machine Q Γ) (c : Machine.Config Q Γ) : Machine.Config Q Γ :=
  ⟨(M.δ c.q (c.tape c.head)).1, Function.update c.tape c.head (M.δ c.q (c.tape c.head)).2.1,
    c.head + (M.δ c.q (c.tape c.head)).2.2.shift⟩

/-- The one-hot code of a finite symbol. -/
def code (α : Type*) [Fintype α] (a : α) : Fin (Fintype.card α) → Bool :=
  fun i ↦ decide (Fintype.equivFin α a = i)

theorem code_injective (α : Type*) [Fintype α] : Function.Injective (code α) := by
  intro a b h
  have := congrFun h (Fintype.equivFin α a)
  simp only [code, decide_true] at this
  exact (Fintype.equivFin α).injective (of_decide_eq_true this.symm).symm

/-- Reading a code back; an unused code reads as a fixed dummy symbol. -/
def uncode (α : Type*) [Fintype α] [Nonempty α] (v : Fin (Fintype.card α) → Bool) : α :=
  open Classical in if h : ∃ a, code α a = v then h.choose else Classical.arbitrary α

theorem uncode_code (α : Type*) [Fintype α] [Nonempty α] (a : α) : uncode α (code α a) = a := by
  have h : ∃ b, code α b = code α a := ⟨a, rfl⟩
  simp only [uncode, h, dite_true]
  exact code_injective α h.choose_spec

/-- The record's marks for `dc` control bits and `ds` bits per tape symbol. -/
structure Sheet (dc ds : ℕ) where
  ctrl : Fin dc → Bool
  tape : ℤ → Fin ds → Bool
  head : ℤ

variable {dc ds : ℕ}

/-- Registers loaded from the record: control bits `0…dc-1`, the scanned symbol's bits
`dc…dc+ds-1`, and every other register clear (the constant zero `dc+ds` among them). -/
def Sheet.load (p : Sheet dc ds) (r : ℕ) : Bool :=
  if h : r < dc then p.ctrl ⟨r, h⟩
  else if h' : r < dc + ds then p.tape p.head ⟨r - dc, by omega⟩ else false

/-- The end of a transition circuit: copy the returned control and symbol bits from the output
registers and move the head as the returned halt and direction bits say. -/
def Sheet.finish (p : Sheet dc ds) (R : ℕ → Bool) : Sheet dc ds :=
  ⟨fun i ↦ R (dc + ds + 5 + i), Function.update p.tape p.head (fun i ↦ R (dc + ds + 5 + (dc + i))),
    p.head + (Move.ofBits (R (dc + ds + 5 + (dc + ds))) (R (dc + ds + 5 + (dc + ds + 1)))).shift⟩

/-- The interface's state: the record's marks, the instruction pointer and the registers. -/
structure Desk (dc ds : ℕ) where
  sheet : Sheet dc ds
  pos : ℕ
  regs : ℕ → Bool

def Desk.start (p : Sheet dc ds) : Desk dc ds := ⟨p, 0, p.load⟩

def nopGate : Gate := ⟨0, 0, 0⟩

/-- Store a returned bit in the current instruction's register and advance the pointer; after
the circuit's last instruction finish the transition and reload. -/
def Desk.store (gs : List Gate) (w : Desk dc ds) (b : Bool) : Desk dc ds :=
  if w.pos + 1 < gs.length then ⟨w.sheet, w.pos + 1, Function.update w.regs (gs.getD w.pos nopGate).d b⟩
  else Desk.start (w.sheet.finish (Function.update w.regs (gs.getD w.pos nopGate).d b))

/-- The two operand bits the interface presents: the current instruction's registers. -/
def Desk.operands (gs : List Gate) (w : Desk dc ds) : Bool × Bool :=
  (w.regs (gs.getD w.pos nopGate).a, w.regs (gs.getD w.pos nopGate).b)

/-- The interface: after a list of returned bits, the operands it presents. -/
def deskOperands (gs : List Gate) (p0 : Sheet dc ds) (bs : List Bool) : Bool × Bool :=
  (bs.foldl (Desk.store gs) (Desk.start p0)).operands gs

/-- The reference returned bits: each the NOR of the operands presented after the earlier ones. -/
def norBits (op : List Bool → Bool × Bool) : ℕ → List Bool
  | 0 => []
  | m + 1 => norBits op m ++ [!((op (norBits op m)).1 || (op (norBits op m)).2)]

/-- One reference instruction: present, return the NOR, store. -/
def Desk.tick (gs : List Gate) (w : Desk dc ds) : Desk dc ds :=
  w.store gs (!((w.operands gs).1 || (w.operands gs).2))

theorem desk_norBits (gs : List Gate) (p0 : Sheet dc ds) (m : ℕ) :
    (norBits (deskOperands gs p0) m).foldl (Desk.store gs) (Desk.start p0) =
      (Desk.tick gs)^[m] (Desk.start p0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [norBits, List.foldl_append, Function.iterate_succ_apply', ← ih]
    rfl

/-- Within a circuit: after `g` reference instructions the registers are the program prefix's. -/
theorem tick_prefix (gs : List Gate) (p : Sheet dc ds) (g : ℕ) (hg : g < gs.length) :
    (Desk.tick gs)^[g] (Desk.start p) = ⟨p, g, runGates p.load (gs.take g)⟩ := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hget : gs.getD g nopGate = gs[g] := by
      rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [Desk.tick, Desk.store, Desk.operands, hg, ite_true, hget]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, runGates_append,
      runGates_cons, runGates_nil]
    rfl

/-- A whole circuit: the transition is finished from the program's registers and reloaded. -/
theorem tick_circuit (gs : List Gate) (hL : 0 < gs.length) (p : Sheet dc ds) :
    (Desk.tick gs)^[gs.length] (Desk.start p) = Desk.start (p.finish (runGates p.load gs)) := by
  obtain ⟨n, hn⟩ : ∃ n, gs.length = n + 1 := ⟨gs.length - 1, by omega⟩
  rw [hn, Function.iterate_succ_apply', tick_prefix gs p n (by omega)]
  have hget : gs.getD n nopGate = gs[n] := by
    rw [List.getD_eq_getElem _ _ (by omega)]
  have hlt : ¬ (n + 1 < gs.length) := by omega
  simp only [Desk.tick, Desk.store, Desk.operands, hlt, ite_false, hget]
  congr 2
  conv_rhs => rw [← List.take_length (l := gs), hn, List.take_add_one,
    List.getElem?_eq_getElem (by omega), Option.toList_some, runGates_append, runGates_cons,
    runGates_nil]
  rfl

theorem tick_circuits (gs : List Gate) (hL : 0 < gs.length) (p : Sheet dc ds) (s : ℕ) :
    (Desk.tick gs)^[s * gs.length] (Desk.start p) =
      Desk.start ((fun p ↦ p.finish (runGates p.load gs))^[s] p) := by
  induction s generalizing p with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, tick_circuit gs hL, ih,
      Function.iterate_succ_apply]

section Machine

variable [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ]

/-- The machine's transition table on its one-hot codes: inputs are the control code then the
scanned symbol's code; outputs the next control's code, the written symbol's code, the halt bit
and the direction bit. Unused codes read as dummy symbols. -/
def Machine.circuit (M : Machine Q Γ)
    (v : Fin (Fintype.card Q + Fintype.card Γ) → Bool)
    (j : Fin (Fintype.card Q + Fintype.card Γ + 2)) : Bool :=
  let o := M.δ (uncode Q fun i ↦ v ⟨i, by omega⟩) (uncode Γ fun i ↦ v ⟨Fintype.card Q + i, by omega⟩)
  if h : j.val < Fintype.card Q then code Q o.1 ⟨j, h⟩
  else if h' : j.val < Fintype.card Q + Fintype.card Γ then code Γ o.2.1 ⟨j - Fintype.card Q, by omega⟩
  else if j.val = Fintype.card Q + Fintype.card Γ then o.2.2.haltBit else o.2.2.dirBit

/-- The compiled NOR program of the machine's transition table. -/
def Machine.program (M : Machine Q Γ) : List Gate :=
  compile (Fintype.card Q + Fintype.card Γ) (Fintype.card Q + Fintype.card Γ + 2) M.circuit

/-- The record's marks for a configuration. -/
def Machine.sheet (c : Machine.Config Q Γ) : Sheet (Fintype.card Q) (Fintype.card Γ) :=
  ⟨code Q c.q, fun z ↦ code Γ (c.tape z), c.head⟩

omit [Nonempty Γ] in
theorem card_add_pos : 1 ≤ Fintype.card Q + Fintype.card Γ := by
  have := Fintype.card_pos (α := Q); omega

/-- PAGE2's loose count for the machine's program. -/
theorem Machine.program_length (M : Machine Q Γ) :
    M.program.length ≤ (Fintype.card Q + Fintype.card Γ + 2) *
      ((4 * (Fintype.card Q + Fintype.card Γ) + 4) * 2 ^ (Fintype.card Q + Fintype.card Γ)) :=
  compile_length _ _ (card_add_pos (Q := Q) (Γ := Γ)) _

theorem Machine.program_pos (M : Machine Q Γ) : 0 < M.program.length := by
  have hk := card_add_pos (Q := Q) (Γ := Γ)
  -- the first output's block ends with two inversions
  unfold Machine.program compile
  rw [List.length_flatMap]
  have h0 : 0 < (outGates (Fintype.card Q + Fintype.card Γ)
      (fun x ↦ M.circuit x ⟨0, by omega⟩) (Fintype.card Q + Fintype.card Γ + 5 + 0)).length := by
    simp [outGates]
  have hmem : (outGates (Fintype.card Q + Fintype.card Γ) (fun x ↦ M.circuit x ⟨0, by omega⟩)
      (Fintype.card Q + Fintype.card Γ + 5 + 0)).length ∈ (List.finRange _).map fun j ↦
      (outGates (Fintype.card Q + Fintype.card Γ) (fun x ↦ M.circuit x j)
        (Fintype.card Q + Fintype.card Γ + 5 + j)).length :=
    List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
  exact lt_of_lt_of_le h0 (List.le_sum_of_mem hmem)

/-- One circuit on the record of a configuration leaves the record of the next configuration. -/
theorem Machine.finish_program (M : Machine Q Γ) (c : Machine.Config Q Γ) :
    (Machine.sheet c).finish (runGates (Machine.sheet c).load M.program) = Machine.sheet (M.step c) := by
  have hk := card_add_pos (Q := Q) (Γ := Γ)
  have hz : (Machine.sheet c).load (rZero (Fintype.card Q + Fintype.card Γ)) = false := by
    simp [Sheet.load]
  have hout (j : Fin (Fintype.card Q + Fintype.card Γ + 2)) :=
    compile_run _ _ hk M.circuit _ hz j
  have hin : (fun i : Fin (Fintype.card Q + Fintype.card Γ) ↦ (Machine.sheet c).load i) =
      fun i : Fin (Fintype.card Q + Fintype.card Γ) ↦ if h : i.val < Fintype.card Q then
        code Q c.q ⟨i, h⟩ else code Γ (c.tape c.head) ⟨i - Fintype.card Q, by omega⟩ := by
    funext i
    simp only [Sheet.load, Machine.sheet]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd i.isLt h2
  have hq : (uncode Q fun i : Fin (Fintype.card Q) ↦ (fun i : Fin (Fintype.card Q + Fintype.card Γ) ↦
      (Machine.sheet c).load i) ⟨i, by omega⟩) = c.q := by
    rw [hin]
    simp only [Fin.is_lt, dite_true]
    exact uncode_code Q c.q
  have ha : (uncode Γ fun i : Fin (Fintype.card Γ) ↦ (fun i : Fin (Fintype.card Q + Fintype.card Γ) ↦
      (Machine.sheet c).load i) ⟨Fintype.card Q + i, by omega⟩) = c.tape c.head := by
    rw [hin]
    simp only [add_lt_iff_neg_left, not_lt_zero, dite_false, add_tsub_cancel_left]
    exact uncode_code Γ _
  have hval (j : Fin (Fintype.card Q + Fintype.card Γ + 2)) :
      runGates (Machine.sheet c).load M.program (Fintype.card Q + Fintype.card Γ + 5 + j) =
        (if h : j.val < Fintype.card Q then code Q (M.δ c.q (c.tape c.head)).1 ⟨j, h⟩
        else if h' : j.val < Fintype.card Q + Fintype.card Γ then
          code Γ (M.δ c.q (c.tape c.head)).2.1 ⟨j - Fintype.card Q, by omega⟩
        else if j.val = Fintype.card Q + Fintype.card Γ then (M.δ c.q (c.tape c.head)).2.2.haltBit
        else (M.δ c.q (c.tape c.head)).2.2.dirBit) := by
    rw [Machine.program, hout j, Machine.circuit, hq, ha]
  simp only [Sheet.finish, Machine.sheet, Machine.step]
  congr 1
  · funext i
    have := hval ⟨i, by omega⟩
    simp only [Fin.is_lt, dite_true] at this
    exact this
  · funext z
    by_cases hz : z = c.head
    · subst hz
      simp only [Function.update_self]
      funext i
      have := hval ⟨Fintype.card Q + i, by omega⟩
      simp only [add_lt_iff_neg_left, not_lt_zero, dite_false, add_lt_add_iff_left, Fin.is_lt,
        dite_true, add_tsub_cancel_left] at this
      exact this
    · simp only [Function.update_of_ne hz]
  · have h1 := hval ⟨Fintype.card Q + Fintype.card Γ, by omega⟩
    have h2 := hval ⟨Fintype.card Q + Fintype.card Γ + 1, by omega⟩
    simp only [show ¬ (Fintype.card Q + Fintype.card Γ < Fintype.card Q) by omega, dite_false,
      lt_self_iff_false, ite_true] at h1
    simp only [show ¬ (Fintype.card Q + Fintype.card Γ + 1 < Fintype.card Q) by omega,
      show ¬ (Fintype.card Q + Fintype.card Γ + 1 < Fintype.card Q + Fintype.card Γ) by omega,
      dite_false, show Fintype.card Q + Fintype.card Γ + 1 ≠ Fintype.card Q + Fintype.card Γ by omega,
      ite_false] at h2
    simp only [Machine.sheet] at h1 h2
    rw [h1, h2, Move.ofBits_bits]

/-- The interface on the reference bits: after `s` circuits (`s · L` returned bits) the record holds
the machine's `s`-th configuration, freshly loaded. -/
theorem Machine.desk_after (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (s : ℕ) :
    (norBits (deskOperands M.program (Machine.sheet c0)) (s * M.program.length)).foldl
        (Desk.store M.program) (Desk.start (Machine.sheet c0)) =
      Desk.start (Machine.sheet (M.step^[s] c0)) := by
  rw [desk_norBits, tick_circuits _ M.program_pos]
  congr 1
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', M.finish_program]

end Machine

/-- The visited tape span: the initially specified cells `[a, b]` (holding the head) and every
head position through `N` steps lie in one interval of at most `(b - a + 1) + N` cells. -/
theorem Machine.visited_span (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (a b : ℤ)
    (ha : a ≤ c0.head) (hb : c0.head ≤ b) (N : ℕ) :
    ∃ lo hi : ℤ, lo ≤ a ∧ b ≤ hi ∧
      (∀ s ≤ N, lo ≤ (M.step^[s] c0).head ∧ (M.step^[s] c0).head ≤ hi) ∧
      hi - lo + 1 ≤ (b - a + 1) + N := by
  have key : ∀ N : ℕ, ∃ mn mx : ℤ, mn ≤ c0.head ∧ c0.head ≤ mx ∧ mx - mn ≤ N ∧
      ∀ s ≤ N, mn ≤ (M.step^[s] c0).head ∧ (M.step^[s] c0).head ≤ mx := by
    intro N
    induction N with
    | zero => exact ⟨c0.head, c0.head, le_rfl, le_rfl, by simp, fun s hs ↦ by
        rw [Nat.le_zero.mp hs]; exact ⟨le_rfl, le_rfl⟩⟩
    | succ N ih =>
      obtain ⟨mn, mx, h1, h2, h3, h4⟩ := ih
      set h' := (M.step^[N + 1] c0).head
      have hstep : |h' - (M.step^[N] c0).head| ≤ 1 := by
        simp only [h', Function.iterate_succ_apply', Machine.step, add_sub_cancel_left]
        exact Move.shift_abs _
      have hN := h4 N le_rfl
      rw [abs_le] at hstep
      refine ⟨min mn h', max mx h', min_le_of_left_le h1, le_max_of_le_left h2, ?_, ?_⟩
      · push_cast; omega
      · intro s hs
        rcases Nat.lt_or_ge s (N + 1) with hlt | hge
        · obtain ⟨l, u⟩ := h4 s (by omega)
          exact ⟨min_le_of_left_le l, le_max_of_le_left u⟩
        · rw [show s = N + 1 by omega]
          exact ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨mn, mx, h1, h2, h3, h4⟩ := key N
  refine ⟨min a mn, max b mx, min_le_left _ _, le_max_left _ _, fun s hs ↦ ?_, by omega⟩
  obtain ⟨l, u⟩ := h4 s hs
  exact ⟨min_le_of_right_le l, le_max_of_le_right u⟩

end
end MindFormal.A705SupportPrograms
