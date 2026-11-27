import MindFormal.Tools.A695LogicPaper.InputBank

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram.InputBank
noncomputable section
open BooleanArithmetic

variable (b digits attempts countRegs : ℕ)

def candidateWord (bits : Fin (attempts*digits) → Bool) (r : Fin attempts) : Fin digits → Bool :=
  fun i ↦ bits (finProdFinEquiv (r,i))

def values (value : ℕ → ℕ) (bits : Fin (attempts*digits) → Bool) (r : ℕ) : ℕ :=
  if hr : r<attempts then wordValue (candidateWord digits attempts bits ⟨r,hr⟩)
  else if r<countRegs then value r%2^(b+1) else 0

/-- The initial arithmetic words are obtained from the literal prepared
bank and the actual sampled input cells. All unused registers read zero. -/
theorem read_filled (value : ℕ → ℕ) (bits : Fin (attempts*digits) → Bool)
    (hwidth : digits≤b+1) :
    readWords b (words b digits attempts countRegs)
      (filled b digits attempts countRegs value bits)=
        values b digits attempts countRegs value bits := by
  funext r
  by_cases hr : r<attempts
  · have he : (fun i ↦ filled b digits attempts countRegs value bits
        (words b digits attempts countRegs r i))=
          zeroExtend (candidateWord digits attempts bits ⟨r,hr⟩) (b+1) := by
      funext i
      simp only [words,hr,ite_true,zeroExtend]
      by_cases hi : i.val<digits
      · simp only [hi,dite_true,ite_true]
        have hb := candidate_address_bound attempts digits r i.val hr hi
        have hp : 0<1+r*digits+i.val := by omega
        simp only [filled,hp,hb,and_self,dite_true]
        congr 1
        apply Fin.ext
        simp only [finProdFinEquiv,Equiv.coe_fn_mk]
        have hm : digits*r=r*digits := Nat.mul_comm _ _
        omega
      · simp only [hi,dite_false,ite_false]
        exact filled_zero b digits attempts countRegs value bits
    change wordValue _=values b digits attempts countRegs value bits r
    rw [he,wordValue_zeroExtend _ hwidth]
    simp only [values,hr,dite_true]
  · by_cases hv : r<countRegs
    · have he : (fun i ↦ filled b digits attempts countRegs value bits
          (words b digits attempts countRegs r i))=literalWord b (value r) := by
        funext i
        simp only [words,hr,ite_false,hv,ite_true]
        exact filled_address b digits attempts countRegs value bits r i hv
      change wordValue _=values b digits attempts countRegs value bits r
      rw [he,literalWord_value]
      simp only [values,hr,dite_false,hv,ite_true]
    · have he : (fun i ↦ filled b digits attempts countRegs value bits
          (words b digits attempts countRegs r i))=fun _ ↦ false := by
        funext i
        simp only [words,hr,ite_false,hv]
        exact filled_zero b digits attempts countRegs value bits
      change wordValue _=values b digits attempts countRegs value bits r
      rw [he,wordValue_zero]
      simp only [values,hr,dite_false,hv,ite_false]

theorem values_candidate (value : ℕ → ℕ) (bits : Fin (attempts*digits) → Bool)
    (r : Fin attempts) : values b digits attempts countRegs value bits r.val=
      (SecurityProgram.blocksEquiv digits attempts bits r).val := by
  simp only [values,r.isLt,dite_true]
  exact (SecurityProgram.blocksEquiv_value digits attempts bits r).symm

theorem values_static (value : ℕ → ℕ) (bits : Fin (attempts*digits) → Bool)
    (r : ℕ) (hr : attempts≤r) (hv : r<countRegs) (hfit : value r<2^(b+1)) :
    values b digits attempts countRegs value bits r=value r := by
  simp [values,show ¬r<attempts by omega,hv,Nat.mod_eq_of_lt hfit]

/-- A bound on the represented table/constants and candidate width
selects all arithmetic word sizes before any random input is evaluated. -/
theorem values_bound (value : ℕ → ℕ) (bits : Fin (attempts*digits) → Bool) (M : ℕ)
    (hbits : 2^digits≤M) (hvalue : ∀ r,r<countRegs → value r≤M) :
    ∀ r,values b digits attempts countRegs value bits r≤M := by
  intro r
  by_cases hr : r<attempts
  · rw [values_candidate b digits attempts countRegs value bits ⟨r,hr⟩]
    exact Nat.le_trans (Nat.le_of_lt (SecurityProgram.blocksEquiv digits attempts bits ⟨r,hr⟩).isLt)
      hbits
  · by_cases hv : r<countRegs
    · simp only [values,hr,dite_false,hv,ite_true]
      exact (Nat.mod_le _ _).trans (hvalue r hv)
    · simp [values,hr,hv]

end
end MindFormal.A695LogicPaper.IntegerProgram.InputBank
