import MindFormal.Tools.A695LogicPaper.GenericLayout
import MindFormal.Tools.A695LogicPaper.ScanAccounting

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper

namespace Description
variable (D : Description)

def Recipe.input (memory marked : ℕ → Bool) : Recipe → Cell
  | .literal atom => {atom := atom}
  | .register r => if marked r then {atom := .blank,candidate := true}
      else {atom := .bit (memory r)}

def inputCells (memory marked : ℕ → Bool) (z : ℤ) : Cell :=
  if z<0 then {atom := .blank} else (D.recipe z.toNat).input memory marked

def slot (r : ℕ) : ℤ := D.reg r+r+1

theorem inputCells_register (memory marked : ℕ → Bool) (r o : ℕ)
    (hr : r<D.registers) (ho : o<D.registerStride) :
    D.inputCells memory marked (D.reg r+o)=(registerRecipe r o).input memory marked := by
  have he : D.reg r+(o : ℤ)=(D.regNat r+o : ℕ) := by simp [reg,Nat.cast_add]
  rw [he]
  simp only [inputCells,Int.natCast_nonneg,not_lt.mpr,↓reduceIte,Int.toNat_natCast,
    recipe_register D r o hr ho]

theorem inputCells_slot (memory marked : ℕ → Bool) (r : ℕ) (hr : r<D.registers) :
    D.inputCells memory marked (D.slot r)=
      if marked r then {atom := .blank,candidate := true} else {atom := .bit (memory r)} := by
  have he : D.slot r=D.reg r+((r+1 : ℕ) : ℤ) := by dsimp [slot]; ring
  rw [he,D.inputCells_register memory marked r (r+1) hr
    (by dsimp [registerStride]; omega)]
  simp [registerRecipe,Recipe.input]

theorem inputCells_candidate (memory marked : ℕ → Bool) (z : ℤ)
    (hc : (D.inputCells memory marked z).candidate=true) :
    ∃ r,r<D.registers ∧ marked r=true ∧ z=D.slot r := by
  by_cases hn : z<0
  · simp [inputCells,hn] at hc
  · simp only [inputCells,hn,↓reduceIte] at hc
    cases he : D.recipe z.toNat with
    | literal atom => simp only [he,Recipe.input,Bool.false_eq_true] at hc
    | register r =>
      rw [he] at hc
      by_cases hm : marked r=true
      · obtain ⟨hr,hz⟩ := (D.recipe_slot z.toNat r).mp he
        refine ⟨r,hr,hm,?_⟩
        dsimp [slot,reg]
        omega
      · simp only [Recipe.input,hm,ite_false,Bool.false_eq_true] at hc

/-- Only positive unary registers may request Draw. Their two neighbors
are literal stroke/separator cells, independent of all sampled values. -/
theorem inputCells_markers (memory marked : ℕ → Bool) (hzero : marked 0=false) :
    RandomInput.Markers (D.inputCells memory marked) := by
  intro z hz
  obtain ⟨r,hr,hm,rfl⟩ := D.inputCells_candidate memory marked z hz
  have hrpos : 0<r := by
    by_contra hn
    have he : r=0 := by omega
    rw [he,hzero] at hm
    cases hm
  refine ⟨?_,?_,?_⟩
  · rw [D.inputCells_slot memory marked r hr,hm]
    rfl
  · have he : D.slot r-1=D.reg r+(r : ℤ) := by dsimp [slot]; ring
    rw [he,D.inputCells_register memory marked r r hr
      (by dsimp [registerStride]; omega)]
    simp [registerRecipe,Recipe.input,show r≠0 by omega]
  · have he : D.slot r+1=D.reg r+((r+2 : ℕ) : ℤ) := by dsimp [slot]; ring
    rw [he,D.inputCells_register memory marked r (r+2) hr
      (by dsimp [registerStride]; omega)]
    simp [registerRecipe,Recipe.input]

theorem slot_bounds (r : ℕ) (hr : r<D.registers) : 4≤D.slot r ∧ D.slot r<D.begin := by
  have hh := D.register_block_bound r (r+1) hr
    (by dsimp [registerStride]; omega)
  dsimp [slot,reg]
  exact_mod_cast hh

theorem slot_strictMono : StrictMono D.slot := by
  intro r s hrs
  dsimp [slot,reg,regNat,registerStride]
  nlinarith

theorem inputCells_data (memory : ℕ → Bool) :
    D.inputCells memory (fun _ ↦ false)=fun z ↦ {atom := D.data (fun r ↦ some (memory r)) z} := by
  funext z
  unfold inputCells data
  split_ifs
  · rfl
  · cases D.recipe z.toNat <;> rfl

end Description
end MindFormal.A695LogicPaper.GenericPaper
