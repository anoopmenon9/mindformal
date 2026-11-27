import MindFormal.Tools.A695LogicPaper.Comparison

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic

/-- Splitting a represented word keeps both its low and its high registers. -/
theorem wordValue_split {a b : ℕ} (w : Fin (a+b) → Bool) :
    wordValue w=wordValue (fun i ↦ w (Fin.castAdd b i))+
      2^a*wordValue (fun i ↦ w (Fin.natAdd a i)) := by
  have he : w=Fin.append (fun i ↦ w (Fin.castAdd b i))
      (fun i ↦ w (Fin.natAdd a i)) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  conv_lhs => rw [he]
  exact wordValue_append _ _

theorem wordValue_low {a b : ℕ} (w : Fin (a+b) → Bool) :
    wordValue (fun i ↦ w (Fin.castAdd b i))=wordValue w%2^a := by
  have hh := congrArg (fun n ↦ n%2^a) (wordValue_split w)
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (wordValue_bound _)] at hh
  exact hh.symm

theorem wordValue_first {b : ℕ} (w : Fin (b+1) → Bool) :
    (w 0).toNat=wordValue w%2 := by
  rw [wordValue]
  cases w 0 <;> simp

theorem compare_destinations (b base : ℕ) (x y : Fin b → ℕ) (one : ℕ) :
    ∀ g∈(compare b base x y one).code,base≤g.2.2 := by
  intro g hg
  rcases List.mem_append.mp hg with hn | ha
  · exact invert_destinations _ _ _ g hn
  · have hh := ripple_destinations b (base+b) x (invert b base y).word one g ha
    omega

theorem compare_preserves (b base : ℕ) (x y : Fin b → ℕ) (one : ℕ) (mem : Memory)
    (i : ℕ) (hi : i<base) : run (compare b base x y one).code mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by
    have hh := compare_destinations b base x y one g hg
    omega)

theorem compare_bound (b base : ℕ) (x y : Fin b → ℕ) (one : ℕ) (ho : one<base) :
    (compare b base x y one).ge<base+18*b := by
  have hh := ripple_carry_bound b (base+b) x (invert b base y).word one
    (ho.trans_le (by omega))
  dsimp only [compare]
  omega

end MindFormal.A695LogicPaper.BooleanArithmetic
