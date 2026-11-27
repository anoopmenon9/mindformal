import MindFormal.Tools.A695LogicPaper.RandomLayout
import MindFormal.Tools.A695LogicPaper.RandomReturn

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

theorem scanData_apply (u : ℕ → Bool) (offset n : ℕ) (f : ℤ → Cell) (z w : ℤ) :
    scanData u offset n f z w=
      if z≤w ∧ w<z+n then
        if (f w).candidate then
          {atom := .bit (u (offset+scanCost f z (w-z).toNat))} else f w
      else f w := by
  by_cases hin : z≤w ∧ w<z+n
  · rw [ite_eq_left hin]
    have hk : (w-z).toNat<n := by omega
    have he : w=z+((w-z).toNat : ℤ) := by omega
    convert scanData_at u offset n f z (w-z).toNat hk using 1 <;> rw [← he]
  · rw [ite_eq_right hin]
    by_cases hb : w<z
    · exact scanData_before u offset n f z w hb
    · exact scanData_after u offset n f z w (by omega)

theorem scanData_unmarked (u : ℕ → Bool) (offset n : ℕ) (f : ℤ → Cell) (z w : ℤ)
    (hc : (f w).candidate=false) : scanData u offset n f z w=f w := by
  rw [scanData_apply]
  simp only [hc,Bool.false_eq_true,ite_false,ite_self]

end MindFormal.A695LogicPaper.RandomInput

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper RandomInput
namespace Description
variable (D : Description)

def scannedMemory (u : ℕ → Bool) (offset : ℕ) (memory marked : ℕ → Bool) (r : ℕ) : Bool :=
  if marked r then u (offset+scanCost (D.inputCells memory marked) 3 (D.slot r-3).toNat)
  else memory r

/-- The scan's final bank is proved from its actual time-indexed writes.
Its populated memory is not an initial input to the native interpreter. -/
theorem scanData_complete (u : ℕ → Bool) (offset : ℕ) (memory marked : ℕ → Bool) :
    scanData u offset (D.begin-3) (D.inputCells memory marked) 3=
      fun z ↦ {atom := D.data (fun r ↦ some (D.scannedMemory u offset memory marked r)) z} := by
  funext z
  rw [scanData_apply]
  by_cases hn : z<0
  · have he : D.inputCells memory marked z={atom := .blank} := by simp [inputCells,hn]
    simp only [show ¬3≤z by omega,false_and,ite_false,he,data,hn,ite_true]
  · cases he : D.recipe z.toNat with
    | literal atom =>
      have hf : D.inputCells memory marked z={atom := atom} := by
        simp only [inputCells,hn,ite_false,he,Recipe.input]
      simp only [hf,data,hn,ite_false,he,Recipe.read,Bool.false_eq_true]
      split_ifs <;> rfl
    | register r =>
      obtain ⟨hr,hslot⟩ := (D.recipe_slot z.toNat r).mp he
      have hz : z=D.slot r := by dsimp [slot,reg]; omega
      have hb := D.slot_bounds r hr
      have hbegin : 4≤D.begin := by dsimp [begin]; omega
      have hin : 3≤z ∧ z<3+((D.begin-3 : ℕ) : ℤ) := by omega
      have hf := D.inputCells_slot memory marked r hr
      subst z
      rw [ite_eq_left hin,hf]
      simp only [data,show ¬D.slot r<0 by omega,ite_false]
      have he' : D.recipe (D.slot r).toNat=.register r := he
      rw [he',Recipe.read,registerAtom]
      cases hm : marked r <;> simp [hm,scannedMemory]

end Description
end MindFormal.A695LogicPaper.GenericPaper
