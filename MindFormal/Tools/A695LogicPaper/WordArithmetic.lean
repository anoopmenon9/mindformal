import MindFormal.Tools.A695LogicPaper.RippleArithmetic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic

theorem wordValue_bound {b : ℕ} (w : Fin b → Bool) : wordValue w<2^b := by
  induction b with
  | zero => simp [wordValue]
  | succ b ih =>
    have hh := ih (fun i ↦ w i.succ)
    have hz : (w 0).toNat≤1 := by cases w 0 <;> decide
    simp only [wordValue,pow_succ]
    omega

theorem wordValue_zero (b : ℕ) : wordValue (fun _ : Fin b ↦ false)=0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [wordValue,Bool.toNat_false,zero_add,ih,mul_zero]

theorem ripple_sum_bound (b base : ℕ) (x y : Fin b → ℕ) (carry : ℕ) :
    ∀ i,(ripple b base x y carry).sum i<base+17*b := by
  induction b generalizing base carry with
  | zero => intro i; exact i.elim0
  | succ b ih =>
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [ripple,Fin.cons_zero]
      omega
    · have hh := ih (base+17) (fun i ↦ x i.succ) (fun i ↦ y i.succ) (base+16) j
      simp only [ripple,Fin.cons_succ]
      omega

theorem ripple_carry_bound (b base : ℕ) (x y : Fin b → ℕ) (carry : ℕ)
    (hc : carry<base) : (ripple b base x y carry).carry<base+17*b := by
  induction b generalizing base carry with
  | zero => simpa only [ripple,Nat.mul_zero,Nat.add_zero] using hc
  | succ b ih =>
    have hh := ih (base+17) (fun i ↦ x i.succ) (fun i ↦ y i.succ) (base+16) (by omega)
    simp only [ripple]
    omega

/-- Modular addition is a consequence of the full retained-carry identity.
The extra carry register remains represented and charged. -/
theorem ripple_mod (b base : ℕ) (x y : Fin b → ℕ) (carry : ℕ)
    (hx : ∀ i,x i<base) (hy : ∀ i,y i<base) (hc : carry<base) (mem : Memory) :
    let result := run (ripple b base x y carry).code mem
    wordValue (fun i ↦ result ((ripple b base x y carry).sum i))=
      (wordValue (fun i ↦ mem (x i))+wordValue (fun i ↦ mem (y i))+(mem carry).toNat)%2^b := by
  have hh := congrArg (fun n ↦ n%2^b) (ripple_correct b base x y carry hx hy hc mem)
  dsimp only at hh ⊢
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (wordValue_bound _)] at hh
  exact hh

end MindFormal.A695LogicPaper.BooleanArithmetic
