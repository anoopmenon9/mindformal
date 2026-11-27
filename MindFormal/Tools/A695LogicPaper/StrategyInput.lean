import MindFormal.Tools.A695LogicPaper.NativeStrategy
import MindFormal.Tools.A695LogicPaper.IntegerWidths
import MindFormal.Tools.A695LogicPaper.InputWords

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram.StrategyInput
noncomputable section
open scoped BigOperators

def countRegs (m n attempts : ℕ) : ℕ := attempts+3+(m+1)*(n+1)

def pay (m n attempts : ℕ) (i : Fin (m+1)) (j : Fin (n+1)) : ℕ :=
  attempts+3+(finProdFinEquiv (i,j)).val

def value {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts r : ℕ) : ℕ :=
  if r=attempts then 0
  else if r=attempts+1 then 1
  else if r=attempts+2 then Q-1
  else if h : attempts+3≤r ∧ r<countRegs m n attempts then
    let ij := finProdFinEquiv.symm
      (⟨r-(attempts+3),by dsimp [countRegs] at h; omega⟩ : Fin ((m+1)*(n+1)))
    SecurityProgram.encodedTable table ij.1 ij.2
  else 0

theorem count_positive (m n attempts : ℕ) : attempts+2<countRegs m n attempts := by
  dsimp [countRegs]
  omega

theorem pay_bounds (m n attempts : ℕ) (i : Fin (m+1)) (j : Fin (n+1)) :
    attempts+3≤pay m n attempts i j ∧ pay m n attempts i j<countRegs m n attempts := by
  have h := (finProdFinEquiv (i,j)).isLt
  dsimp only [pay,countRegs]
  omega

theorem value_zero {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ) :
    value table Q attempts attempts=0 := by simp [value]

theorem value_one {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ) :
    value table Q attempts (attempts+1)=1 := by simp [value]

theorem value_bound {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ) :
    value table Q attempts (attempts+2)=Q-1 := by simp [value]

theorem value_pay {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ) (Q attempts : ℕ)
    (i : Fin (m+1)) (j : Fin (n+1)) :
    value table Q attempts (pay m n attempts i j)=SecurityProgram.encodedTable table i j := by
  have hp := pay_bounds m n attempts i j
  have h0 : pay m n attempts i j≠attempts := by omega
  have h1 : pay m n attempts i j≠attempts+1 := by omega
  have h2 : pay m n attempts i j≠attempts+2 := by omega
  have he : (⟨pay m n attempts i j-(attempts+3),
      by dsimp [countRegs] at hp; omega⟩ : Fin ((m+1)*(n+1)))=finProdFinEquiv (i,j) := by
    apply Fin.ext
    simp [pay]
  simp only [value,h0,h1,h2,ite_false,hp,and_self,dite_true,he,Equiv.symm_apply_apply]

def candidates (attempts : ℕ) : List ℕ := List.ofFn (fun i : Fin attempts ↦ i.val)

def assembly (m n Q attempts : ℕ) : Assembly (Fin 3 → ℕ) :=
  nativeStrategy Q (pay m n attempts) attempts (attempts+1) (attempts+2)
    (candidates attempts) (countRegs m n attempts)

def inputBound {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) : ℕ :=
  2^digits+∑ r : Fin (countRegs m n attempts),value table Q attempts r.val

theorem inputBound_bits {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) : 2^digits ≤ (inputBound table Q digits attempts) := by
  dsimp [inputBound]
  omega

theorem inputBound_value {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts r : ℕ) (hr : r<countRegs m n attempts) :
    value table Q attempts r ≤ (inputBound table Q digits attempts) := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin (countRegs m n attempts) ↦ value table Q attempts j.val)
    (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨r,hr⟩ : Fin (countRegs m n attempts)))
  change value table Q attempts r≤_ at h
  dsimp [inputBound]
  exact h.trans (Nat.le_add_left _ _)

def width {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) : ℕ :=
  sufficientWidth (inputBound table Q digits attempts) (assembly m n Q attempts).commands

theorem width_lower {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) : inputBound table Q digits attempts≤width table Q digits attempts :=
  growth_lower _ _

theorem width_digits {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) : digits≤width table Q digits attempts+1 := by
  have h0 := digits.lt_two_pow_self
  have h1 := inputBound_bits table Q digits attempts
  have h2 := width_lower table Q digits attempts
  omega

theorem static_fits {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts r : ℕ) (hr : r<countRegs m n attempts) :
    value table Q attempts r<2^(width table Q digits attempts+1) := by
  have h0 := inputBound_value table Q digits attempts r hr
  have h1 := width_lower table Q digits attempts
  have h2 := (width table Q digits attempts+1).lt_two_pow_self
  omega

theorem input_fits {m n : ℕ} (table : Fin (m+1) → Fin (n+1) → ℚ)
    (Q digits attempts : ℕ) (bits : Fin (attempts*digits) → Bool) :
    Fits (width table Q digits attempts) (assembly m n Q attempts).commands
      (InputBank.values (width table Q digits attempts) digits attempts (countRegs m n attempts)
        (value table Q attempts) bits) := by
  apply sufficientWidth_fits
  exact InputBank.values_bound _ _ _ _ _ _ _ (inputBound_bits table Q digits attempts)
    (fun r hr ↦ inputBound_value table Q digits attempts r hr)

end
end MindFormal.A695LogicPaper.IntegerProgram.StrategyInput
