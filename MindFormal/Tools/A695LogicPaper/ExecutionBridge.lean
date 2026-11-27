import MindFormal.Tools.A695LogicPaper.DonePadding

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper
open scoped BigOperators

theorem execute_succ (u : ℕ → Bool) (offset n : ℕ) (s : Tape Symbol) :
    execute u offset (n+1) s=next (u (offset+n)) (execute u offset n s) := by
  rw [execute_append]
  rfl

theorem drawVisits_sum (u : ℕ → Bool) (offset n : ℕ) (s : Tape Symbol) :
    drawVisits u offset n s=
      ∑ k∈Finset.range n,(decide ((execute u offset k s).view=drawView)).toNat := by
  induction n with
  | zero => simp [drawVisits]
  | succ n ih =>
    rw [drawVisits_append,ih,Finset.sum_range_succ]
    simp only [drawVisits,Nat.add_zero]

theorem drawVisits_filter (u : ℕ → Bool) (offset n : ℕ) (s : Tape Symbol) :
    drawVisits u offset n s=
      ((Finset.range n).filter (fun k ↦ (execute u offset k s).view=drawView)).card := by
  classical
  rw [drawVisits_sum,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : (execute u offset k s).view=drawView <;> simp [h]

/-- The same local execution is the ideal comparator used by the native
coupling theorem. Its prepared start is a real idempotent center write. -/
theorem execute_ideal (u : ℕ → Bool) (s : Tape Symbol) (n : ℕ) :
    execute u 0 n s=
      PrivatePaper.idealTape s drawView bitGlyph (.write 1 (s.view 1)) table u n := by
  induction n with
  | zero => exact (center_idempotent s).symm
  | succ n ih =>
    rw [execute_succ,ih]
    simp only [PrivatePaper.idealTape,next,Nat.zero_add]
    split_ifs <;> rfl

theorem ideal_draw_count (u : ℕ → Bool) (s : Tape Symbol) (n : ℕ) :
    ((Finset.range n).filter (fun k ↦
      (PrivatePaper.idealTape s drawView bitGlyph (.write 1 (s.view 1)) table u k).view=
        drawView)).card=drawVisits u 0 n s := by
  rw [drawVisits_filter]
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [execute_ideal]

end MindFormal.A695LogicPaper.RandomInput
