import MindFormal.Tools.A695LogicPaper.InputBits
import MindFormal.Tools.A695LogicPaper.IntegerCommands

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram.InputBank
noncomputable section
open BooleanArithmetic

variable (b digits attempts countRegs : ℕ)

def zeroBit : ℕ := attempts*digits+1

def oneBit : ℕ := attempts*digits+2

def base : ℕ := attempts*digits+3

def fresh : ℕ := base digits attempts+countRegs*(b+1)

def address (r : ℕ) (i : Fin (b+1)) : ℕ := base digits attempts+r*(b+1)+i.val

def words (r : ℕ) (i : Fin (b+1)) : ℕ :=
  if r<attempts then
    if i.val<digits then 1+r*digits+i.val else zeroBit digits attempts
  else if r<countRegs then address b digits attempts r i else zeroBit digits attempts

def memory (value : ℕ → ℕ) (a : ℕ) : Bool :=
  if base digits attempts≤a ∧ a<fresh b digits attempts countRegs then
    literalWord b (value ((a-base digits attempts)/(b+1)))
      ⟨(a-base digits attempts)%(b+1),Nat.mod_lt _ (by omega)⟩
  else decide (a=oneBit digits attempts)

def marked (a : ℕ) : Bool := decide (0<a ∧ a≤attempts*digits)

def filled (value : ℕ → ℕ) (bits : Fin (attempts*digits) → Bool) (a : ℕ) : Bool :=
  if h : 0<a ∧ a≤attempts*digits then bits ⟨a-1,by omega⟩
  else memory b digits attempts countRegs value a

theorem words_bound :
    ∀ r i,words b digits attempts countRegs r i<fresh b digits attempts countRegs := by
  intro r i
  unfold words
  split_ifs with hr hi hv
  · have h := candidate_address_bound attempts digits r i.val hr hi
    dsimp [fresh,base]
    omega
  · dsimp [zeroBit,fresh,base]
    omega
  · have h := Nat.mul_le_mul_right (b+1) (Nat.succ_le_of_lt hv)
    rw [Nat.succ_mul] at h
    have hi := i.isLt
    dsimp [address,fresh]
    omega
  · dsimp [zeroBit,fresh,base]
    omega

theorem zero_bound : zeroBit digits attempts<fresh b digits attempts countRegs := by
  dsimp [zeroBit,fresh,base]
  omega

theorem one_bound : oneBit digits attempts<fresh b digits attempts countRegs := by
  dsimp [oneBit,fresh,base]
  omega

theorem memory_zero (value : ℕ → ℕ) :
    memory b digits attempts countRegs value (zeroBit digits attempts)=false := by
  simp [memory,zeroBit,oneBit,base]

theorem memory_one (value : ℕ → ℕ) :
    memory b digits attempts countRegs value (oneBit digits attempts)=true := by
  simp [memory,oneBit,base]

theorem memory_address (value : ℕ → ℕ) (r : ℕ) (i : Fin (b+1)) (hr : r<countRegs) :
    memory b digits attempts countRegs value (address b digits attempts r i)=
      literalWord b (value r) i := by
  have hmul := Nat.mul_le_mul_right (b+1) (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at hmul
  have hi := i.isLt
  have hlo : base digits attempts≤address b digits attempts r i := by dsimp [address]; omega
  have hup : address b digits attempts r i<fresh b digits attempts countRegs := by
    dsimp [address,fresh]
    omega
  have hsub : address b digits attempts r i-base digits attempts=r*(b+1)+i.val := by
    dsimp [address]
    omega
  simp only [memory,hlo,hup,and_self,ite_true,hsub]
  have hd : (r*(b+1)+i.val)/(b+1)=r := by
    rw [Nat.mul_comm r (b+1),Nat.mul_add_div (by omega),Nat.div_eq_of_lt i.isLt,Nat.add_zero]
  have hm : (r*(b+1)+i.val)%(b+1)=i.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
  simp only [hd,hm]

theorem filled_zero (value : ℕ → ℕ) (bits : Fin (attempts*digits) → Bool) :
    filled b digits attempts countRegs value bits (zeroBit digits attempts)=false := by
  rw [filled,dite_eq_right (by dsimp [zeroBit]; omega)]
  exact memory_zero b digits attempts countRegs value

theorem filled_one (value : ℕ → ℕ) (bits : Fin (attempts*digits) → Bool) :
    filled b digits attempts countRegs value bits (oneBit digits attempts)=true := by
  rw [filled,dite_eq_right (by dsimp [oneBit]; omega)]
  exact memory_one b digits attempts countRegs value

theorem filled_address (value : ℕ → ℕ) (bits : Fin (attempts*digits) → Bool)
    (r : ℕ) (i : Fin (b+1)) (hr : r<countRegs) :
    filled b digits attempts countRegs value bits (address b digits attempts r i)=
      literalWord b (value r) i := by
  rw [filled,dite_eq_right (by dsimp [address,base]; omega)]
  exact memory_address b digits attempts countRegs value r i hr

theorem marked_zero : marked digits attempts 0=false := by simp [marked]

theorem marked_support (a : ℕ) (ha : marked digits attempts a=true) : a≤attempts*digits :=
  (of_decide_eq_true ha).2

end
end MindFormal.A695LogicPaper.IntegerProgram.InputBank
