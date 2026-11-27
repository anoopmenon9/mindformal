import MindFormal.Tools.A695LogicPaper.BitCounts

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram

theorem unit_firstAccepted {r : ℕ} (word : Fin r → Fin 1) (hr : 0<r) :
    firstAccepted 1 word=some 0 := by
  cases r with
  | zero => omega
  | succ r =>
    simp [firstAccepted]

/-- The pure grid uses the same interpreter with no random input cells.
A positive attempt count executes the deterministic zero candidate once. -/
theorem pure_grid_no_draws (attempts : ℕ) (hr : 0<attempts) :
    bitCount 1=0 ∧ attempts*bitCount 1=0 ∧ rejectionPrice 1 attempts=0 := by
  refine ⟨unit_grid_no_draw,by rw [unit_grid_no_draw,Nat.mul_zero],?_⟩
  simpa only [pow_zero] using dyadic_no_rejection 0 attempts hr

end MindFormal.A695LogicPaper.SecurityProgram
