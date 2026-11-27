import MindFormal.Tools.A695LogicPaper.RandomScan

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

def markerCount (f : ℤ → Cell) : ℤ → ℕ → ℕ
  | _,0 => 0
  | z,n+1 => (f z).candidate.toNat+markerCount f (z+1) n

/-- The exact number of Draws is counted from blank marker syntax, not
from sampled values, successful computations or an externally given trace. -/
theorem scanCost_eq (f : ℤ → Cell) (z : ℤ) (n : ℕ) :
    scanCost f z n=5*n+markerCount f z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [scanCost,markerCount,ih]
    cases (f z).candidate <;> simp only [Bool.false_eq_true,ite_false,
      ite_true,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem scanCost_append (f : ℤ → Cell) (z : ℤ) (n m : ℕ) :
    scanCost f z (n+m)=scanCost f z n+scanCost f (z+n) m := by
  induction n generalizing z with
  | zero => simp only [scanCost,Nat.cast_zero,add_zero,zero_add]
  | succ n ih =>
    rw [Nat.succ_add,scanCost,scanCost,ih]
    simp only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm]

theorem scanData_before (u : ℕ → Bool) (offset n : ℕ) (f : ℤ → Cell) (z w : ℤ)
    (hw : w<z) : scanData u offset n f z w=f w := by
  induction n generalizing offset f z with
  | zero => rfl
  | succ n ih =>
    rw [scanData,ih _ _ _ (by omega)]
    split_ifs
    · exact writeBit_other f z _ w (by omega)
    · rfl

theorem scanData_after (u : ℕ → Bool) (offset n : ℕ) (f : ℤ → Cell) (z w : ℤ)
    (hw : z+n≤w) : scanData u offset n f z w=f w := by
  induction n generalizing offset f z with
  | zero => rfl
  | succ n ih =>
    rw [scanData,ih _ _ _ (by push_cast at hw; omega)]
    split_ifs
    · exact writeBit_other f z _ w (by omega)
    · rfl

/-- Each literal random-input cell contains the original innovation at its
own deterministic command time. Earlier writes do not alter later times. -/
theorem scanData_at (u : ℕ → Bool) (offset n : ℕ) (f : ℤ → Cell) (z : ℤ)
    (k : ℕ) (hk : k<n) :
    scanData u offset n f z (z+k)=
      if (f (z+k)).candidate then
        {atom := .bit (u (offset+scanCost f z k))} else f (z+k) := by
  induction n generalizing offset f z k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.cast_zero,add_zero,scanData]
      rw [scanData_before u _ n _ (z+1) z (by omega)]
      cases hz : (f z).candidate <;>
        simp only [Bool.false_eq_true,ite_false,ite_true,scanCost,Nat.add_zero,
          writeBit_at]
    | succ k =>
      have hkn : k<n := by omega
      have hp : z+((k+1 : ℕ) : ℤ)=(z+1)+k := by push_cast; ring
      rw [hp,scanData,ih _ _ _ k hkn]
      cases hz : (f z).candidate with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [← hp,scanCost]
        simp only [hz,Bool.false_eq_true,ite_false]
        simp only [Nat.add_assoc]
      | true =>
        simp only [ite_true]
        rw [writeBit_other f z (u offset) ((z+1)+k) (by omega)]
        rw [scanCost_write,← hp,scanCost]
        simp only [hz,ite_true]
        simp only [Nat.add_assoc]

end MindFormal.A695LogicPaper.RandomInput
