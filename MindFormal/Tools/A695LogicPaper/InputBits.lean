import MindFormal.Tools.A695LogicPaper.FiniteBits

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic

def zeroExtend {digits : ℕ} (word : Fin digits → Bool) (width : ℕ) (i : Fin width) : Bool :=
  if h : i.val<digits then word ⟨i.val,h⟩ else false

/-- Candidate bits occupy the low positions of the full integer register.
Every higher position is represented by the actual constant-zero register. -/
theorem wordValue_zeroExtend {digits width : ℕ} (word : Fin digits → Bool)
    (hwidth : digits≤width) : wordValue (zeroExtend word width)=wordValue word := by
  induction digits generalizing width with
  | zero =>
    have he : zeroExtend word width=fun _ ↦ false := by funext i; simp [zeroExtend]
    rw [he,wordValue_zero]
    rfl
  | succ digits ih =>
    cases width with
    | zero => omega
    | succ width =>
      have ht : (fun i : Fin width ↦ zeroExtend word (width+1) i.succ)=
          zeroExtend (fun i : Fin digits ↦ word i.succ) width := by
        funext i
        simp only [zeroExtend,Fin.val_succ,Nat.add_lt_add_iff_right]
        split_ifs <;> rfl
      change (zeroExtend word (width+1) 0).toNat+2*wordValue
        (fun i : Fin width ↦ zeroExtend word (width+1) i.succ)=
          (word 0).toNat+2*wordValue (fun i : Fin digits ↦ word i.succ)
      have hz : zeroExtend word (width+1) 0=word 0 := by simp [zeroExtend]
      rw [hz,ht,ih _ (by omega)]

end MindFormal.A695LogicPaper.BooleanArithmetic

namespace MindFormal.A695LogicPaper.IntegerProgram
noncomputable section

def literalWord (b value : ℕ) : Fin (b+1) → Bool :=
  (SecurityProgram.binaryEquiv (b+1)).symm
    ⟨value%2^(b+1),Nat.mod_lt _ (by positivity)⟩

theorem literalWord_value (b value : ℕ) :
    BooleanArithmetic.wordValue (literalWord b value)=value%2^(b+1) := by
  have h := SecurityProgram.binaryEquiv_value (b+1) (literalWord b value)
  rw [literalWord,Equiv.apply_symm_apply] at h
  exact h.symm

theorem candidate_address_bound (attempts digits r i : ℕ)
    (hr : r<attempts) (hi : i<digits) : 1+r*digits+i≤attempts*digits := by
  have h := Nat.mul_le_mul_right digits (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at h
  omega

end
end MindFormal.A695LogicPaper.IntegerProgram
