import MindFormal.Example.A617Settling.ActReturn
set_option linter.style.header false

/-! Each sender's native toggle changes every receiver's ST7 read.
The sender and the other receivers retain their different exact weights. -/
namespace MindFormal.A617Settling
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A]

def toggleBit (m : A → Bool) (b : A) : A → Bool := Function.update m b (!(m b))

theorem received_toggle (m : A → Bool) (b a : A) :
    A595Continuing.received (toggleBit m b) a-A595Continuing.received m a =
      (A595Continuing.bitValue (!(m b))-A595Continuing.bitValue (m b)) *
        (if a=b then 1 else ((2 : ℝ)*(max 1 (Fintype.card A-1) : ℕ))⁻¹) := by
  by_cases hab : a=b
  · subst a
    have hs : (∑ k ∈ Finset.univ.erase b, A595Continuing.bitValue (toggleBit m b k)) =
        ∑ k ∈ Finset.univ.erase b, A595Continuing.bitValue (m k) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [toggleBit,Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    unfold A595Continuing.received
    rw [hs]
    simp only [toggleBit,Function.update_self,ite_true,mul_one]
    ring
  · have hsum : (∑ k ∈ Finset.univ.erase a,
        (A595Continuing.bitValue (toggleBit m b k)-A595Continuing.bitValue (m k))) =
        A595Continuing.bitValue (!(m b))-A595Continuing.bitValue (m b) := by
      calc
        _ = A595Continuing.bitValue (toggleBit m b b)-A595Continuing.bitValue (m b) := by
          apply Finset.sum_eq_single b
          · intro k _ hkb
            simp [toggleBit,Function.update_of_ne hkb]
          · intro hb
            exact False.elim (hb (Finset.mem_erase.mpr ⟨Ne.symm hab,Finset.mem_univ b⟩))
        _ = _ := by simp [toggleBit]
    rw [Finset.sum_sub_distrib] at hsum
    simp only [A595Continuing.received,toggleBit,Function.update_of_ne hab,ite_eq_right hab]
    rw [show (∑ k ∈ Finset.univ.erase a,
      A595Continuing.bitValue (Function.update m b (!(m b)) k)) =
        (∑ k ∈ Finset.univ.erase a,A595Continuing.bitValue (m k))+
          (A595Continuing.bitValue (!(m b))-A595Continuing.bitValue (m b)) by
      simpa only [toggleBit,add_comm] using (eq_add_of_sub_eq hsum)]
    ring

theorem received_toggle_ne (m : A → Bool) (b a : A) :
    A595Continuing.received (toggleBit m b) a ≠ A595Continuing.received m a := by
  have hd : (0 : ℝ) < 2*(max 1 (Fintype.card A-1) : ℕ) := by
    have hn : (0 : ℕ) < max 1 (Fintype.card A-1) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    positivity
  have hs := received_toggle m b a
  have hw : (if a=b then (1 : ℝ) else
      ((2 : ℝ)*(max 1 (Fintype.card A-1) : ℕ))⁻¹) ≠ 0 := by
    split_ifs <;> positivity
  intro he
  rw [he,sub_self] at hs
  have hz := (mul_eq_zero.mp hs.symm).resolve_right hw
  cases hb : m b <;> norm_num [hb,A595Continuing.bitValue] at hz

end
end MindFormal.A617Settling
