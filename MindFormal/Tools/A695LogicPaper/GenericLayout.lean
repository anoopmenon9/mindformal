import MindFormal.Tools.A595Paper.ProgramComplete

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.GenericPaper
open A595Paper

/-- Only finite addresses and their bounds describe the program. No
execution trace, output bit, optimizer or random input is supplied here. -/
structure Description where
  registers : ℕ
  instructions : ℕ
  positive : 0<registers
  address : ℕ → Fin 3 → ℕ
  bounded : ∀ g,instructions>g → ∀ j,address g j<registers

namespace Description
variable (D : Description)

def registerStride : ℕ := D.registers+4
def fieldStride : ℕ := D.registers+2
def instructionStride : ℕ := 3*D.registers+8
def begin : ℕ := 4+D.registerStride*D.registers
def finish : ℕ := D.begin+D.instructionStride*D.instructions
def span : ℕ := D.finish+7
def regNat (r : ℕ) : ℕ := 4+D.registerStride*r
def instructionNat (g : ℕ) : ℕ := D.begin+D.instructionStride*g
def fieldNat (g : ℕ) (j : Fin 3) : ℕ := D.instructionNat g+1+D.fieldStride*j.val
def reg (r : ℕ) : ℤ := D.regNat r
def instruction (g : ℕ) : ℤ := D.instructionNat g
def field (g : ℕ) (j : Fin 3) : ℤ := D.fieldNat g j

inductive Recipe where
  | literal (atom : Atom)
  | register (number : ℕ)
  deriving DecidableEq

def Recipe.read (memory : Registers) : Recipe → Atom
  | .literal atom => atom
  | .register r => registerAtom (memory r)

def registerRecipe (r o : ℕ) : Recipe :=
  if o=0 then .literal .register
  else if o≤r then .literal .stroke
  else if o=r+1 then .register r
  else if o=r+2 then .literal .separator else .literal .blank

def fieldRecipe (address o : ℕ) : Recipe :=
  if o=0 then .literal .field
  else if o≤address then .literal .stroke
  else if o=address+1 then .literal .separator else .literal .blank

def instructionRecipe (g o : ℕ) : Recipe :=
  if o=0 then .literal .instruction
  else if o=D.instructionStride-1 then .literal .separator
  else fieldRecipe (D.address g ⟨(o-1)/D.fieldStride%3,Nat.mod_lt _ (by omega)⟩)
    ((o-1)%D.fieldStride)

def recipe (z : ℕ) : Recipe :=
  if z<3 then .literal .blank
  else if z=3 then .literal .bank
  else if z<D.begin then registerRecipe ((z-4)/D.registerStride) ((z-4)%D.registerStride)
  else if z<D.finish then D.instructionRecipe ((z-D.begin)/D.instructionStride)
    ((z-D.begin)%D.instructionStride)
  else if z=D.finish then .literal .finish else .literal .blank

def data (memory : Registers) (z : ℤ) : Atom :=
  if z<0 then .blank else (D.recipe z.toNat).read memory

theorem strides : 0<D.registerStride ∧ 0<D.fieldStride ∧ 0<D.instructionStride ∧
    D.instructionStride=3*D.fieldStride+2 := by
  dsimp [registerStride,fieldStride,instructionStride]
  omega

theorem register_block_bound (r o : ℕ) (hr : r<D.registers) (ho : o<D.registerStride) :
    4≤D.regNat r+o ∧ D.regNat r+o<D.begin := by
  have hm := Nat.mul_le_mul_left D.registerStride (show r+1≤D.registers by omega)
  simp only [Nat.mul_add,Nat.mul_one] at hm
  dsimp [regNat,begin]
  omega

theorem instruction_block_bound (g o : ℕ)
    (hg : g<D.instructions) (ho : o<D.instructionStride) :
    D.begin≤D.instructionNat g+o ∧ D.instructionNat g+o<D.finish := by
  have hm := Nat.mul_le_mul_left D.instructionStride (show g+1≤D.instructions by omega)
  simp only [Nat.mul_add,Nat.mul_one] at hm
  dsimp [instructionNat,finish]
  omega

theorem recipe_register (r o : ℕ) (hr : r<D.registers) (ho : o<D.registerStride) :
    D.recipe (D.regNat r+o)=registerRecipe r o := by
  have hb := D.register_block_bound r o hr ho
  have hq : (D.regNat r+o-4)/D.registerStride=r := by
    simp only [regNat,Nat.add_assoc,Nat.add_sub_cancel_left]
    rw [Nat.mul_add_div D.strides.1,Nat.div_eq_of_lt ho,Nat.add_zero]
  have hm : (D.regNat r+o-4)%D.registerStride=o := by
    simp only [regNat,Nat.add_assoc,Nat.add_sub_cancel_left]
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho]
  simp only [recipe,show ¬D.regNat r+o<3 by omega,
    show D.regNat r+o≠3 by omega,hb.2,↓reduceIte,hq,hm]

theorem recipe_instruction (g o : ℕ) (hg : g<D.instructions) (ho : o<D.instructionStride) :
    D.recipe (D.instructionNat g+o)=D.instructionRecipe g o := by
  have hb := D.instruction_block_bound g o hg ho
  have hbegin : 4≤D.begin := by dsimp [begin]; omega
  have hq : (D.instructionNat g+o-D.begin)/D.instructionStride=g := by
    simp only [instructionNat,Nat.add_assoc,Nat.add_sub_cancel_left]
    rw [Nat.mul_add_div D.strides.2.2.1,Nat.div_eq_of_lt ho,Nat.add_zero]
  have hm : (D.instructionNat g+o-D.begin)%D.instructionStride=o := by
    simp only [instructionNat,Nat.add_assoc,Nat.add_sub_cancel_left]
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho]
  simp only [recipe,show ¬D.instructionNat g+o<3 by omega,
    show D.instructionNat g+o≠3 by omega,show ¬D.instructionNat g+o<D.begin by omega,
    hb.2,↓reduceIte,hq,hm]

theorem instructionRecipe_field (g : ℕ) (j : Fin 3) (o : ℕ) (ho : o<D.fieldStride) :
    D.instructionRecipe g (1+D.fieldStride*j.val+o)=fieldRecipe (D.address g j) o := by
  have hj : j.val≤2 := by omega
  have hm := Nat.mul_le_mul_left D.fieldStride hj
  have hstr := D.strides
  have hq : (1+D.fieldStride*j.val+o-1)/D.fieldStride=j.val := by
    simp only [Nat.add_assoc,Nat.add_sub_cancel_left]
    rw [Nat.mul_add_div hstr.2.1,Nat.div_eq_of_lt ho,Nat.add_zero]
  have hmod : (1+D.fieldStride*j.val+o-1)%D.fieldStride=o := by
    simp only [Nat.add_assoc,Nat.add_sub_cancel_left]
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho]
  have he : (⟨j.val%3,Nat.mod_lt _ (by omega)⟩ : Fin 3)=j := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt j.isLt
  simp only [instructionRecipe,show 1+D.fieldStride*j.val+o≠0 by omega,
    show 1+D.fieldStride*j.val+o≠D.instructionStride-1 by omega,
    ↓reduceIte,hq,hmod,he]

theorem data_register (memory : Registers) (r o : ℕ)
    (hr : r<D.registers) (ho : o<D.registerStride) :
    D.data memory (D.reg r+o)=(registerRecipe r o).read memory := by
  have he : D.reg r+(o : ℤ)=(D.regNat r+o : ℕ) := by simp [reg,Nat.cast_add]
  rw [he]
  simp only [data,Int.natCast_nonneg,not_lt.mpr,↓reduceIte,Int.toNat_natCast,
    recipe_register D r o hr ho]

theorem data_instruction (memory : Registers) (g o : ℕ)
    (hg : g<D.instructions) (ho : o<D.instructionStride) :
    D.data memory (D.instruction g+o)=(D.instructionRecipe g o).read memory := by
  have he : D.instruction g+(o : ℤ)=(D.instructionNat g+o : ℕ) := by
    simp [instruction,Nat.cast_add]
  rw [he]
  simp only [data,Int.natCast_nonneg,not_lt.mpr,↓reduceIte,Int.toNat_natCast,
    recipe_instruction D g o hg ho]

theorem data_field (memory : Registers) (g : ℕ) (j : Fin 3) (o : ℕ)
    (hg : g<D.instructions) (ho : o<D.fieldStride) :
    D.data memory (D.field g j+o)=(fieldRecipe (D.address g j) o).read memory := by
  have hj : j.val≤2 := by omega
  have hm := Nat.mul_le_mul_left D.fieldStride hj
  have hs := D.strides
  have hbound : 1+D.fieldStride*j.val+o<D.instructionStride := by omega
  have he : D.field g j+(o : ℤ)=D.instruction g+
      ((1+D.fieldStride*j.val+o : ℕ) : ℤ) := by
    simp only [field,instruction,fieldNat,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring
  rw [he,D.data_instruction memory g _ hg hbound,D.instructionRecipe_field g j o ho]

theorem register_read (memory : Registers) (r : ℕ) (hr : r<D.registers) :
    D.data memory (D.reg r+r+1)=registerAtom (memory r) := by
  have hstr : r+1<D.registerStride := by dsimp [registerStride]; omega
  have he : D.reg r+(r : ℤ)+1=D.reg r+((r+1 : ℕ) : ℤ) := by push_cast; ring
  rw [he,D.data_register memory r (r+1) hr hstr]
  simp [registerRecipe,Recipe.read]

theorem register_tag (memory : Registers) (r : ℕ) (hr : r<D.registers) :
    D.data memory (D.reg r)=.register := by
  simpa [registerRecipe,Recipe.read] using
    D.data_register memory r 0 hr D.strides.1

theorem register_field (memory : Registers) (r : ℕ) (hr : r<D.registers) :
    UnaryField (D.data memory) (D.reg r) r := by
  constructor
  · intro k hk
    have hstr : k+1<D.registerStride := by dsimp [registerStride]; omega
    have he : D.reg r+(k : ℤ)+1=D.reg r+((k+1 : ℕ) : ℤ) := by push_cast; ring
    rw [he,D.data_register memory r (k+1) hr hstr]
    simp [registerRecipe,show k+1≤r by omega,Recipe.read]
  · rw [D.register_read memory r hr]
    cases memory r <;> simp [registerAtom]

theorem field_tag (memory : Registers) (g : ℕ) (j : Fin 3) (hg : g<D.instructions) :
    D.data memory (D.field g j)=.field := by
  simpa [fieldRecipe,Recipe.read] using D.data_field memory g j 0 hg D.strides.2.1

theorem unary_field (memory : Registers) (g : ℕ) (j : Fin 3) (hg : g<D.instructions) :
    UnaryField (D.data memory) (D.field g j) (D.address g j) := by
  have ha := D.bounded g hg j
  constructor
  · intro k hk
    have hstr : k+1<D.fieldStride := by dsimp [fieldStride]; omega
    have he : D.field g j+(k : ℤ)+1=D.field g j+((k+1 : ℕ) : ℤ) := by push_cast; ring
    rw [he,D.data_field memory g j (k+1) hg hstr]
    simp [fieldRecipe,show k+1≤D.address g j by omega,Recipe.read]
  · have hstr : D.address g j+1<D.fieldStride := by dsimp [fieldStride]; omega
    have he : D.field g j+(D.address g j : ℤ)+1=
        D.field g j+((D.address g j+1 : ℕ) : ℤ) := by push_cast; ring
    rw [he,D.data_field memory g j _ hg hstr]
    simp [fieldRecipe,Recipe.read]

theorem registerRecipe_no_instruction (memory : Registers) (r o : ℕ) :
    (registerRecipe r o).read memory≠.instruction := by
  unfold registerRecipe
  split_ifs <;> simp only [Recipe.read] <;> try decide
  cases memory r <;> simp [registerAtom]

theorem registerRecipe_no_register (memory : Registers) (r o : ℕ) (ho : o≠0) :
    (registerRecipe r o).read memory≠.register := by
  simp only [registerRecipe,ho,↓reduceIte]
  split_ifs <;> simp only [Recipe.read] <;> try decide
  cases memory r <;> simp [registerAtom]

theorem register_chain (memory : Registers) :
    RegisterChain (D.data memory) D.reg D.registers := by
  refine ⟨?_,D.register_tag memory,D.register_field memory,?_,?_⟩
  · intro r hr
    change (0 : ℤ)≤(D.regNat r : ℤ)
    exact_mod_cast (Nat.zero_le (D.regNat r))
  · intro r hr
    dsimp [reg,regNat,registerStride]
    nlinarith
  · intro r hr z hz hlo
    have hspan : D.reg (r+1)=D.reg r+D.registerStride := by
      simp [reg,regNat,Nat.mul_add,Nat.cast_add]
      ring
    have ho : (z-D.reg r).toNat<D.registerStride := by rw [hspan] at hlo; omega
    have hn : (z-D.reg r).toNat≠0 := by omega
    have he : z=D.reg r+((z-D.reg r).toNat : ℤ) := by omega
    rw [he,D.data_register memory r _ (by omega) ho]
    exact ⟨registerRecipe_no_register memory r _ hn,registerRecipe_no_instruction memory r _⟩

theorem fieldRecipe_not_slot (address o r : ℕ) : fieldRecipe address o≠.register r := by
  unfold fieldRecipe
  split_ifs <;> intro h <;> cases h

theorem instructionRecipe_not_slot (g o r : ℕ) : D.instructionRecipe g o≠.register r := by
  unfold instructionRecipe
  split_ifs <;> try { intro h; cases h }
  exact fieldRecipe_not_slot _ _ _

theorem registerRecipe_slot (r o s : ℕ) :
    registerRecipe r o=.register s ↔ o=r+1 ∧ s=r := by
  by_cases h0 : o=0
  · simp [registerRecipe,h0]
  by_cases hlo : o≤r
  · simp [registerRecipe,h0,hlo,show o≠r+1 by omega]
  by_cases hs : o=r+1
  · simp [registerRecipe,hs,eq_comm]
  by_cases hsep : o=r+2
  · simp [registerRecipe,hsep]
  · simp [registerRecipe,h0,hlo,hs,hsep]

theorem recipe_slot (z r : ℕ) :
    D.recipe z=.register r ↔ r<D.registers ∧ z=D.regNat r+r+1 := by
  constructor
  · intro h
    by_cases hsmall : z<3
    · simp only [recipe,hsmall,↓reduceIte] at h
      cases h
    by_cases hbank : z=3
    · simp only [recipe,hbank,↓reduceIte] at h
      cases h
    by_cases hreg : z<D.begin
    · have hs : registerRecipe ((z-4)/D.registerStride) ((z-4)%D.registerStride)=
          .register r := by
        simpa only [recipe,hsmall,hbank,hreg,↓reduceIte] using h
      obtain ⟨he,hq⟩ := (registerRecipe_slot _ _ _).mp hs
      have hd := Nat.mod_add_div (z-4) D.registerStride
      rw [← hq] at he hd
      rw [he] at hd
      have hr : r<D.registers := by
        by_contra hn
        have hm := Nat.mul_le_mul_left D.registerStride (show D.registers≤r by omega)
        dsimp [begin] at hreg
        omega
      exact ⟨hr,by dsimp [regNat]; omega⟩
    by_cases hins : z<D.finish
    · have hs : D.instructionRecipe ((z-D.begin)/D.instructionStride)
          ((z-D.begin)%D.instructionStride)=.register r := by
        simpa only [recipe,hsmall,hbank,hreg,hins,↓reduceIte] using h
      exact False.elim (D.instructionRecipe_not_slot _ _ _ hs)
    by_cases hend : z=D.finish
    · simp only [recipe,hsmall,hbank,hreg,hins,↓reduceIte] at h
      rw [ite_eq_left hend] at h
      cases h
    · simp only [recipe,hsmall,hbank,hreg,hins,hend,↓reduceIte] at h
      cases h
  · rintro ⟨hr,rfl⟩
    have ho : r+1<D.registerStride := by dsimp [registerStride]; omega
    have he : D.regNat r+r+1=D.regNat r+(r+1) := by omega
    rw [he,D.recipe_register r (r+1) hr ho]
    simp [registerRecipe]

theorem data_write (memory : Registers) (r : ℕ) (hr : r<D.registers) (bit : Bool) :
    Function.update (D.data memory) (D.reg r+r+1) (.bit bit)=
      D.data (Function.update memory r (some bit)) := by
  funext z
  by_cases hz : z=D.reg r+r+1
  · subst z
    rw [Function.update_self,D.register_read _ r hr]
    simp [registerAtom]
  · rw [Function.update_of_ne hz]
    unfold data
    split_ifs with hneg
    · rfl
    · cases he : D.recipe z.toNat with
      | literal atom => rfl
      | register s =>
        have hs : s≠r := by
          intro hsr
          subst s
          have hslot := (D.recipe_slot z.toNat r).mp he
          dsimp [reg] at hz
          omega
        simp only [Recipe.read,Function.update_of_ne hs]

theorem fieldRecipe_no_bank (memory : Registers) (a o : ℕ) :
    (fieldRecipe a o).read memory≠.bank := by
  unfold fieldRecipe
  split_ifs <;> simp only [Recipe.read] <;> decide

theorem registerRecipe_no_bank (memory : Registers) (r o : ℕ) :
    (registerRecipe r o).read memory≠.bank := by
  unfold registerRecipe
  split_ifs <;> simp only [Recipe.read] <;> try decide
  cases memory r <;> simp [registerAtom]

theorem instructionRecipe_no_bank (memory : Registers) (g o : ℕ) :
    (D.instructionRecipe g o).read memory≠.bank := by
  unfold instructionRecipe
  split_ifs <;> simp only [Recipe.read] <;> try decide
  exact fieldRecipe_no_bank _ _ _

theorem recipe_bank (memory : Registers) (z : ℕ) :
    (D.recipe z).read memory=.bank ↔ z=3 := by
  have hb : 4≤D.begin := by dsimp [begin]; omega
  by_cases hz : z=3
  · subst z
    simp [recipe,Recipe.read]
  · constructor
    · intro h
      by_cases hsmall : z<3
      · simp only [recipe,hsmall,↓reduceIte,Recipe.read] at h
        cases h
      by_cases hreg : z<D.begin
      · exact False.elim (registerRecipe_no_bank memory _ _
          (by simpa only [recipe,hsmall,hz,hreg,↓reduceIte] using h))
      by_cases hins : z<D.finish
      · exact False.elim (D.instructionRecipe_no_bank memory _ _
          (by simpa only [recipe,hsmall,hz,hreg,hins,↓reduceIte] using h))
      by_cases hend : z=D.finish
      · simp only [recipe,hsmall,hz,hreg,hins,↓reduceIte] at h
        rw [ite_eq_left hend] at h
        cases h
      · simp only [recipe,hsmall,hz,hreg,hins,hend,↓reduceIte,Recipe.read] at h
        cases h
    · exact False.elim ∘ hz

theorem data_bank (memory : Registers) (z : ℤ) : D.data memory z=.bank ↔ z=3 := by
  unfold data
  split_ifs with hn
  · constructor
    · intro h
      cases h
    · intro h
      omega
  · rw [D.recipe_bank]
    omega

theorem fieldRecipe_read_shape (memory : Registers) (a o : ℕ) :
    (fieldRecipe a o).read memory=.field ∨ (fieldRecipe a o).read memory=.stroke ∨
      (fieldRecipe a o).read memory=.separator ∨ (fieldRecipe a o).read memory=.blank := by
  unfold fieldRecipe
  split_ifs <;> simp [Recipe.read]

theorem fieldRecipe_not_instruction (memory : Registers) (a o : ℕ) :
    (fieldRecipe a o).read memory≠.instruction := by
  rcases fieldRecipe_read_shape memory a o with h|h|h|h <;> rw [h] <;> decide

theorem fieldRecipe_not_finish (memory : Registers) (a o : ℕ) :
    (fieldRecipe a o).read memory≠.finish := by
  rcases fieldRecipe_read_shape memory a o with h|h|h|h <;> rw [h] <;> decide

theorem fieldRecipe_not_field (memory : Registers) (a o : ℕ) (ho : o≠0) :
    (fieldRecipe a o).read memory≠.field := by
  simp only [fieldRecipe,ho,↓reduceIte]
  split_ifs <;> simp only [Recipe.read] <;> decide

theorem instructionRecipe_not_instruction (memory : Registers) (g o : ℕ) (ho : o≠0) :
    (D.instructionRecipe g o).read memory≠.instruction := by
  simp only [instructionRecipe,ho,↓reduceIte]
  split_ifs
  · change Atom.separator≠Atom.instruction
    decide
  · exact fieldRecipe_not_instruction _ _ _

theorem instructionRecipe_not_finish (memory : Registers) (g o : ℕ) :
    (D.instructionRecipe g o).read memory≠.finish := by
  unfold instructionRecipe
  split_ifs <;> simp only [Recipe.read] <;> try decide
  exact fieldRecipe_not_finish _ _ _

theorem instruction_next (g : ℕ) :
    D.instruction (g+1)=D.instruction g+D.instructionStride := by
  simp only [instruction,instructionNat,Nat.mul_add,Nat.mul_one,Nat.cast_add]
  ring

theorem field_eq (g : ℕ) (j : Fin 3) :
    D.field g j=D.instruction g+1+(D.fieldStride : ℤ)*j.val := by
  simp only [field,fieldNat,instruction,Nat.cast_add,Nat.cast_mul,Nat.cast_one]

theorem instruction_tag (memory : Registers) (g : ℕ) (hg : g<D.instructions) :
    D.data memory (D.instruction g)=.instruction := by
  simpa [instructionRecipe,Recipe.read,show D.instructionStride≠1 by
    dsimp [instructionStride]; omega] using
      D.data_instruction memory g 0 hg D.strides.2.2.1

theorem instruction_gap (memory : Registers) (g : ℕ) (hg : g<D.instructions) (z : ℤ)
    (hz : D.instruction g+1≤z) (hnext : z<D.instruction (g+1)) :
    D.data memory z≠.instruction ∧ D.data memory z≠.finish := by
  rw [D.instruction_next] at hnext
  have ho : (z-D.instruction g).toNat<D.instructionStride := by omega
  have hn : (z-D.instruction g).toNat≠0 := by omega
  have he : z=D.instruction g+((z-D.instruction g).toNat : ℤ) := by omega
  rw [he,D.data_instruction memory g _ hg ho]
  exact ⟨D.instructionRecipe_not_instruction memory g _ hn,
    D.instructionRecipe_not_finish memory g _⟩

theorem field_interior (memory : Registers) (g : ℕ) (j : Fin 3) (hg : g<D.instructions)
    (z : ℤ) (hz : D.field g j<z) (hnext : z<D.field g j+D.fieldStride) :
    D.data memory z≠.field := by
  have ho : (z-D.field g j).toNat<D.fieldStride := by omega
  have hn : (z-D.field g j).toNat≠0 := by omega
  have he : z=D.field g j+((z-D.field g j).toNat : ℤ) := by omega
  rw [he,D.data_field memory g j _ hg ho]
  exact fieldRecipe_not_field memory _ _ hn

theorem last_field_gap (memory : Registers) (g : ℕ) (hg : g<D.instructions) (z : ℤ)
    (hz : D.field g 2<z) (hnext : z≤D.instruction (g+1)-1) :
    D.data memory z≠.field := by
  have hs := D.strides
  have hsI : (D.instructionStride : ℤ)=3*(D.fieldStride : ℤ)+2 := by
    exact_mod_cast hs.2.2.2
  rw [D.instruction_next] at hnext
  by_cases he : z=D.instruction g+((D.instructionStride-1 : ℕ) : ℤ)
  · rw [he,D.data_instruction memory g _ hg (by omega)]
    simp [instructionRecipe,Recipe.read,show D.instructionStride-1≠0 by
      dsimp [instructionStride]; omega]
  · apply D.field_interior memory g 2 hg z hz
    have hf := D.field_eq g 2
    norm_num only [Fin.val_two] at hf
    have hcast : ((D.instructionStride-1 : ℕ) : ℤ)=(D.instructionStride : ℤ)-1 := by
      simp only [Nat.cast_sub (show 1≤D.instructionStride by omega),Nat.cast_one]
    omega

theorem first_gap (memory : Registers) (z : ℤ) (hz : 3≤z)
    (hfirst : z<D.instruction 0) : D.data memory z≠.instruction := by
  have hb : 4≤D.begin := by dsimp [begin]; omega
  by_cases he : z=3
  · subst z
    simp [data,recipe,Recipe.read]
  · have hn : ¬z<0 := by omega
    have h0 : ¬z.toNat<3 := by omega
    have h3 : z.toNat≠3 := by omega
    have hp : z.toNat<D.begin := by
      have hfirst' : z<(D.begin : ℤ) := by simpa [instruction,instructionNat] using hfirst
      omega
    simp only [data,hn,↓reduceIte,recipe,h0,h3,hp]
    exact registerRecipe_no_instruction _ _ _

theorem end_tag (memory : Registers) : D.data memory (D.instruction D.instructions)=.finish := by
  have hb : 4≤D.begin := by dsimp [begin]; omega
  have hf : D.begin≤D.finish := by dsimp [finish]; omega
  change D.data memory (D.finish : ℤ)=.finish
  simp [data,recipe,Recipe.read,show ¬D.finish<3 by omega,show D.finish≠3 by omega,
    show ¬D.finish<D.begin by omega]

theorem instructionNat_le_finish (g : ℕ) (hg : g≤D.instructions) :
    D.instructionNat g≤D.finish := by
  have hm := Nat.mul_le_mul_left D.instructionStride hg
  dsimp [instructionNat,finish]
  omega

theorem fieldNat_span (g : ℕ) (j : Fin 3) (hg : g<D.instructions) :
    D.fieldNat g j+D.address g j+2≤D.span := by
  have hnext := D.instructionNat_le_finish (g+1) (by omega)
  have hj : j.val≤2 := by omega
  have hm := Nat.mul_le_mul_left D.fieldStride hj
  have ha := D.bounded g hg j
  have hs := D.strides
  dsimp only [instructionNat] at hnext
  rw [Nat.mul_add,Nat.mul_one] at hnext
  dsimp only [fieldNat,instructionNat,span]
  have hf : D.fieldStride=D.registers+2 := rfl
  omega

theorem instruction_fields (memory : Registers) (g : ℕ) (hg : g<D.instructions) :
    InstructionFields (D.data memory) D.reg D.registers D.span (D.field g) (D.address g) := by
  refine ⟨fun j ↦ D.unary_field memory g j hg,fun j ↦ D.field_tag memory g j hg,
    D.bounded g hg,?_,?_,?_,?_,?_,?_⟩
  · intro j r hr
    have hslot := (D.register_block_bound r (r+1) hr
      (show r+1<D.registerStride by dsimp [registerStride]; omega)).2
    have hm : D.begin≤D.fieldNat g j := by dsimp [fieldNat,instructionNat]; omega
    change (D.regNat r : ℤ)+(r : ℤ)+1<(D.fieldNat g j : ℤ)
    exact_mod_cast (show D.regNat r+r+1<D.fieldNat g j by omega)
  · intro j
    change (D.fieldNat g j : ℤ)+(D.address g j : ℤ)+2≤(D.span : ℤ)
    exact_mod_cast D.fieldNat_span g j hg
  · rw [D.field_eq,D.field_eq]
    norm_num only [Fin.val_zero,Fin.val_one,mul_zero,mul_one,add_zero]
    have hs : 1≤D.fieldStride := by dsimp [fieldStride]; omega
    omega
  · rw [D.field_eq,D.field_eq]
    norm_num only [Fin.val_one,Fin.val_two,mul_one]
    have hs : 1≤D.fieldStride := by dsimp [fieldStride]; omega
    omega
  · intro z hz hlo
    apply D.field_interior memory g 0 hg z (by omega)
    have h0 := D.field_eq g 0
    have h1 := D.field_eq g 1
    norm_num only [Fin.val_zero,Fin.val_one,mul_zero,mul_one,add_zero] at h0 h1
    omega
  · intro z hz hlo
    apply D.field_interior memory g 1 hg z (by omega)
    have h1 := D.field_eq g 1
    have h2 := D.field_eq g 2
    norm_num only [Fin.val_one,Fin.val_two,mul_one] at h1 h2
    omega

theorem register_span : D.registers≤D.span := by
  dsimp [span,finish,begin,registerStride]
  nlinarith [Nat.zero_le (D.instructionStride*D.instructions)]

/-- The layout is constructed from the finite program's literal unary
addresses, for all sizes. Every search and bit write is then performed by
the installed fixed NOR interpreter. -/
def layout : CodeLayout D.registers D.instructions D.span where
  reg := D.reg
  instruction := D.instruction
  fieldPos := D.field
  address := D.address
  data := D.data
  register_bound := D.register_span
  register_zero := by simp [reg,regNat]
  bank := D.register_chain
  bank_unique := D.data_bank
  fields := D.instruction_fields
  read := D.register_read
  write := D.data_write
  first_lower := by
    change (3 : ℤ)≤(D.instructionNat 0 : ℤ)
    exact_mod_cast (show 3≤D.instructionNat 0 by dsimp [instructionNat,begin]; omega)
  first_gap := D.first_gap
  instruction_tag := D.instruction_tag
  first_field := by intro g _; simp [field,fieldNat,instruction]
  last_field_lower := by
    intro g _
    rw [D.field_eq]
    norm_num only [Fin.val_two]
    have hf : (0 : ℤ)≤D.fieldStride := by positivity
    omega
  instruction_order := by intro g _; rw [D.instruction_next]; have hs := D.strides; omega
  instruction_gap := D.instruction_gap
  instruction_span := by
    intro g hg
    change (D.instructionNat g : ℤ)≤(D.span : ℤ)
    exact_mod_cast (D.instructionNat_le_finish g hg).trans (by dsimp [span]; omega)
  end_tag := D.end_tag
  last_field_upper := by
    intro g _
    rw [D.field_eq,D.instruction_next]
    norm_num only [Fin.val_two]
    have hsI : (D.instructionStride : ℤ)=3*(D.fieldStride : ℤ)+2 := by
      exact_mod_cast D.strides.2.2.2
    have hs := D.strides
    omega
  last_field_gap := D.last_field_gap

theorem encoding_size :
    D.span=D.registers*(D.registers+4)+D.instructions*(3*D.registers+8)+11 := by
  dsimp [span,finish,begin,registerStride,instructionStride]
  ring

end Description
end MindFormal.A695LogicPaper.GenericPaper
