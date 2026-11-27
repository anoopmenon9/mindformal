import MindFormal.Tools.A695LogicPaper.IntegerSequence

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

/-- A deliberately loose input-size bound is enough to choose the word
width before evaluating any optimizer or random input. -/
def growth (M : ℕ) : ℕ → ℕ
  | 0 => M
  | n+1 => growth ((M+1)^2) n

theorem operation_bound (M : ℕ) (v : Values) (hv : ∀ r,v r≤M) (op : Operation) :
    op.eval v≤(M+1)^2 := by
  cases op with
  | add x y => dsimp [Operation.eval]; nlinarith [hv x,hv y]
  | mul x y =>
    have hh := Nat.mul_le_mul (hv x) (hv y)
    dsimp [Operation.eval]
    nlinarith
  | ge x y =>
    dsimp [Operation.eval]
    have hp : 0<(M+1)^2 := by positivity
    cases decide (v y≤v x) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  | select c x y =>
    dsimp [Operation.eval]
    split_ifs <;> nlinarith [hv x,hv y]

theorem growth_lower (M n : ℕ) : M≤growth M n := by
  induction n generalizing M with
  | zero => exact le_rfl
  | succ n ih =>
    have hh := ih ((M+1)^2)
    rw [growth]
    nlinarith

theorem command_bound (M : ℕ) (v : Values) (hv : ∀ r,v r≤M) (c : Command) :
    ∀ r,c.eval v r≤(M+1)^2 := by
  intro r
  by_cases hr : r=c.destination
  · subst r
    simpa only [Command.eval,Function.update_self] using operation_bound M v hv c.operation
  · simp only [Command.eval,Function.update_of_ne hr]
    nlinarith [hv r]

theorem evaluate_bound (M : ℕ) (v : Values) (hv : ∀ r,v r≤M) (cs : List Command) :
    ∀ r,evaluate cs v r≤growth M cs.length := by
  induction cs generalizing M v with
  | nil => exact hv
  | cons c cs ih => exact ih ((M+1)^2) (c.eval v) (command_bound M v hv c)

/-- Every finite input-bounded program has an explicit sufficient word
width. The size depends only on the input bound and instruction count. -/
theorem fits_of_bound (M b : ℕ) (v : Values) (hv : ∀ r,v r≤M) (cs : List Command)
    (hw : growth M cs.length<2^(b+1)) : Fits b cs v := by
  induction cs generalizing M v with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_,ih ((M+1)^2) (c.eval v) (command_bound M v hv c) hw⟩
    have hh := growth_lower ((M+1)^2) cs.length
    exact (operation_bound M v hv c.operation).trans_lt (hh.trans_lt hw)

def sufficientWidth (M : ℕ) (cs : List Command) : ℕ := growth M cs.length

theorem sufficientWidth_fits (M : ℕ) (v : Values) (hv : ∀ r,v r≤M) (cs : List Command) :
    Fits (sufficientWidth M cs) cs v := by
  apply fits_of_bound M _ v hv cs
  have hh := (growth M cs.length+1).lt_two_pow_self
  dsimp only [sufficientWidth]
  omega

end MindFormal.A695LogicPaper.IntegerProgram
