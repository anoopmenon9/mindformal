import MindFormal.Tools.A695LogicPaper.StrategyEvaluation
import MindFormal.Tools.A695LogicPaper.CompilePositive
import MindFormal.Tools.A695LogicPaper.OptimizerCost
import MindFormal.Tools.A695LogicPaper.SamplerCost

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.IntegerProgram.StrategyInput
noncomputable section
open BooleanArithmetic

variable {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ) (Q digits attempts : ℕ)

def placement : Placement (width table Q digits attempts) where
  fresh := InputBank.fresh (width table Q digits attempts) digits attempts (countRegs m n attempts)
  words := InputBank.words (width table Q digits attempts) digits attempts (countRegs m n attempts)

def compiled : Compiled (width table Q digits attempts) :=
  compile (width table Q digits attempts) (InputBank.zeroBit digits attempts)
    (InputBank.oneBit digits attempts) (assembly m n Q attempts).commands
    (placement table Q digits attempts)

def sampledMemory (bits : Fin (attempts*digits) → Bool) : Memory :=
  InputBank.filled (width table Q digits attempts) digits attempts (countRegs m n attempts)
    (value table Q attempts) bits

theorem compiled_read (bits : Fin (attempts*digits) → Bool) :
    readWords (width table Q digits attempts) (compiled table Q digits attempts).placement.words
      (run (compiled table Q digits attempts).code (sampledMemory table Q digits attempts bits))=
        evaluate (assembly m n Q attempts).commands (inputValues table Q digits attempts bits) := by
  have hw := InputBank.words_bound (width table Q digits attempts) digits attempts
    (countRegs m n attempts)
  have hz := InputBank.zero_bound (width table Q digits attempts) digits attempts
    (countRegs m n attempts)
  have ho := InputBank.one_bound (width table Q digits attempts) digits attempts
    (countRegs m n attempts)
  have hr := InputBank.read_filled (width table Q digits attempts) digits attempts
    (countRegs m n attempts) (value table Q attempts) bits (width_digits table Q digits attempts)
  have hfit : Fits (width table Q digits attempts) (assembly m n Q attempts).commands
      (readWords (width table Q digits attempts) (placement table Q digits attempts).words
        (sampledMemory table Q digits attempts bits)) := by
    dsimp only [placement,sampledMemory]
    rw [hr]
    exact input_fits table Q digits attempts bits
  have h := compile_correct (width table Q digits attempts) (InputBank.zeroBit digits attempts)
    (InputBank.oneBit digits attempts) (assembly m n Q attempts).commands
    (placement table Q digits attempts) hw hz ho (sampledMemory table Q digits attempts bits)
    (InputBank.filled_zero _ _ _ _ _ _) (InputBank.filled_one _ _ _ _ _ _) hfit
  dsimp only [placement,sampledMemory] at h
  rw [hr] at h
  exact h

theorem compiled_words_bound : ∀ r i,(compiled table Q digits attempts).placement.words r i<
    (compiled table Q digits attempts).placement.fresh :=
  compile_bound _ _ _ _ _ (InputBank.words_bound _ _ _ _)
    (InputBank.zero_bound _ _ _ _) (InputBank.one_bound _ _ _ _)

theorem compiled_positive (hQ : 0<Q) : 0<(compiled table Q digits attempts).code.length := by
  apply compile_positive
  have h := (assembly_spec table Q digits attempts hQ (fun _ ↦ false)).1
  rw [h]
  omega

/-- Every output bit is computed by the emitted unpruned NOR list. The
width was selected from input size, including all later intermediates. -/
theorem compiled_output (hQ : 0<Q) (bits : Fin (attempts*digits) → Bool) :
    let accepted := SecurityProgram.firstAccepted Q
      (SecurityProgram.blocksEquiv digits attempts bits)
    ∀ i,readWords (width table Q digits attempts)
      (compiled table Q digits attempts).placement.words
      (run (compiled table Q digits attempts).code (sampledMemory table Q digits attempts bits))
      ((assembly m n Q attempts).result i)=
        ![sampleState accepted 0,sampleState accepted 1,
          (SecurityProgram.selectCount (SecurityProgram.optimize table Q)
            (accepted.getD 0)).val] i := by
  dsimp only
  intro i
  rw [compiled_read]
  exact (assembly_spec table Q digits attempts hQ bits).2.2 i

/-- A cap on the actual whole gate list, retaining grid rejection,
optimizer comparisons, every rejection trial and cumulative selection. -/
theorem compiled_gate_cap (hQ : 0<Q) :
    (compiled table Q digits attempts).code.length≤
      10000*(m+1)*(n+1)*(Q+1)^(m+1)*(width table Q digits attempts+1)^2+
        10000*(m+attempts+2)*(width table Q digits attempts+1)^2 := by
  have hc := compile_cost (width table Q digits attempts) (InputBank.zeroBit digits attempts)
    (InputBank.oneBit digits attempts) (assembly m n Q attempts).commands
    (placement table Q digits attempts)
  have hl := (assembly_spec table Q digits attempts hQ (fun _ ↦ false)).1
  rw [hl] at hc
  have ho := optimizer_integer_cap Q m n
  have hs := sampler_integer_cap m attempts
  have htotal : Q+(2*(m+1)+n*(2*(m+1)+2))+
      (Q+1)^(m+1)*(n*(2*(m+1)+2)+5*(m+1)+7)+5*attempts+4*m+1≤
        100*(m+1)*(n+1)*(Q+1)^(m+1)+100*(m+attempts+2) := by omega
  have hm := Nat.mul_le_mul_right (100*(width table Q digits attempts+1)^2) htotal
  apply hc.trans
  convert hm using 1
  ring

end
end MindFormal.A695LogicPaper.IntegerProgram.StrategyInput
