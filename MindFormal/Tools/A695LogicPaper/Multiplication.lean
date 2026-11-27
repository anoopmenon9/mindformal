import MindFormal.Tools.A695LogicPaper.MaskedArithmetic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.BooleanArithmetic

structure WordProgram (width : ℕ) where
  code : List Instruction
  word : Fin width → ℕ

def multiplyCost (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => multiplyCost b r+3*b+17*(b+r+1)

/-- Binary schoolbook multiplication, keeping every afterRow product,
comparison-free addition and carry register. No multiplication result is
an input register or a program-generation parameter. -/
def multiply : (r b base : ℕ) → (Fin r → ℕ) → (Fin b → ℕ) → ℕ → WordProgram (b+r)
  | 0,_,_,_,_,zreg => ⟨[],fun _ ↦ zreg⟩
  | r+1,b,base,x,y,zreg =>
    let rest := multiply r b base (fun i ↦ x i.succ) y zreg
    let maskBase := base+multiplyCost b r
    let row := mask b maskBase y (x 0)
    let shifted : Fin (b+(r+1)) → ℕ := Fin.cons zreg rest.word
    let padded : Fin (b+(r+1)) → ℕ := Fin.append row.word (fun _ : Fin (r+1) ↦ zreg)
    let addition := ripple (b+(r+1)) (maskBase+3*b) shifted padded zreg
    ⟨rest.code++row.code++addition.code,addition.sum⟩

theorem multiply_count (r b base : ℕ) (x : Fin r → ℕ) (y : Fin b → ℕ) (zreg : ℕ) :
    (multiply r b base x y zreg).code.length=multiplyCost b r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [multiply,List.length_append,ih,mask_count,ripple_count,multiplyCost]
    omega

theorem multiply_cap (b r : ℕ) (hr : r≤b) : multiplyCost b r≤37*b*r := by
  induction r with
  | zero => simp [multiplyCost]
  | succ r ih =>
    have hh := ih (by omega)
    rw [multiplyCost]
    nlinarith

theorem multiplier_fifty (b base : ℕ) (x y : Fin b → ℕ) (zreg : ℕ) :
    (multiply b b base x y zreg).code.length≤50*b^2 := by
  rw [multiply_count]
  have hh := multiply_cap b b le_rfl
  nlinarith

theorem multiply_destinations (r b base : ℕ) (x : Fin r → ℕ) (y : Fin b → ℕ)
    (zreg : ℕ) : ∀ g∈(multiply r b base x y zreg).code,base≤g.2.2 := by
  induction r with
  | zero => simp [multiply]
  | succ r ih =>
    intro g hg
    rcases List.mem_append.mp hg with hf | ha
    · rcases List.mem_append.mp hf with hh | hm
      · exact ih (fun i ↦ x i.succ) g hh
      · have h := mask_destinations b (base+multiplyCost b r) y (x 0) g hm
        omega
    · have h := ripple_destinations (b+(r+1)) (base+multiplyCost b r+3*b) _ _ zreg g ha
      omega

theorem multiply_preserves (r b base : ℕ) (x : Fin r → ℕ) (y : Fin b → ℕ)
    (zreg : ℕ) (mem : Memory) (i : ℕ) (hi : i<base) :
    run (multiply r b base x y zreg).code mem i=mem i :=
  run_preserves _ _ _ (fun g hg ↦ by
    have hh := multiply_destinations r b base x y zreg g hg
    omega)

theorem multiply_word_bound (r b base : ℕ) (x : Fin r → ℕ) (y : Fin b → ℕ)
    (zreg : ℕ) (hz : zreg<base) :
    ∀ i,(multiply r b base x y zreg).word i<base+multiplyCost b r := by
  cases r with
  | zero => simpa only [multiply,multiplyCost,Nat.add_zero] using fun _ : Fin b ↦ hz
  | succ r =>
    intro i
    have he : base+multiplyCost b (r+1)=
        (base+multiplyCost b r+3*b)+17*(b+(r+1)) := by
      simp only [multiplyCost]
      omega
    rw [he]
    exact ripple_sum_bound _ _ _ _ zreg i

/-- The complete product is computed by the represented NOR gates.
The final carry vanishes because the product fits the proved output width;
all internal carries still occupy registers and remain charged. -/
theorem multiply_correct (r b base : ℕ) (x : Fin r → ℕ) (y : Fin b → ℕ)
    (zreg : ℕ) (hx : ∀ i,x i<base) (hy : ∀ i,y i<base) (hz : zreg<base)
    (mem : Memory) (hzero : mem zreg=false) :
    wordValue (fun i ↦ run (multiply r b base x y zreg).code mem
      ((multiply r b base x y zreg).word i))=
      wordValue (fun i ↦ mem (x i))*wordValue (fun i ↦ mem (y i)) := by
  induction r with
  | zero => simp [multiply,run,wordValue,hzero,wordValue_zero]
  | succ r ih =>
    let rest := multiply r b base (fun i ↦ x i.succ) y zreg
    let mid := run rest.code mem
    let mb := base+multiplyCost b r
    let row := mask b mb y (x 0)
    let afterRow := run row.code mid
    let shifted : Fin (b+(r+1)) → ℕ := Fin.cons zreg rest.word
    let padded : Fin (b+(r+1)) → ℕ := Fin.append row.word (fun _ : Fin (r+1) ↦ zreg)
    let addition := ripple (b+(r+1)) (mb+3*b) shifted padded zreg
    let result := run addition.code afterRow
    have hr := ih (fun i ↦ x i.succ) (fun i ↦ hx i.succ)
    have hrest : wordValue (fun i ↦ mid (rest.word i))=
        wordValue (fun i : Fin r ↦ mem (x i.succ))*wordValue (fun i ↦ mem (y i)) := hr
    have hrestbound : ∀ i,rest.word i<mb := multiply_word_bound r b base _ y zreg hz
    have hxb : x 0<mb := (hx 0).trans_le (by dsimp [mb]; omega)
    have hyb : ∀ i,y i<mb := fun i ↦ (hy i).trans_le (by dsimp [mb]; omega)
    have hzb : zreg<mb := hz.trans_le (by dsimp [mb]; omega)
    have hzmid : mid zreg=false := (multiply_preserves r b base _ y zreg mem zreg hz).trans hzero
    have hxmid : mid (x 0)=mem (x 0) := multiply_preserves r b base _ y zreg mem _ (hx 0)
    have hymid : (fun i ↦ mid (y i))=(fun i ↦ mem (y i)) := by
      funext i
      exact multiply_preserves r b base _ y zreg mem _ (hy i)
    have hzpartial : afterRow zreg=false :=
      (mask_preserves b mb y (x 0) mid zreg hzb).trans hzmid
    have hrow : wordValue (fun i ↦ afterRow (row.word i))=
        (mem (x 0)).toNat*wordValue (fun i ↦ mem (y i)) := by
      have hh := mask_value b mb y (x 0) hyb hxb mid
      rw [hxmid,hymid] at hh
      exact hh
    have hsbound : ∀ i,shifted i<mb+3*b := by
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hzb.trans_le (by omega)
      · exact (hrestbound j).trans_le (by omega)
    have hpbound : ∀ i,padded i<mb+3*b := by
      intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa only [padded,Fin.append_left] using mask_word_bound b mb y (x 0) j
      · simpa only [padded,Fin.append_right] using hzb.trans_le (by omega : mb≤mb+3*b)
    have hshift : (fun i ↦ afterRow (shifted i))=
        Fin.cons false (fun i ↦ mid (rest.word i)) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hzpartial
      · exact mask_preserves b mb y (x 0) mid _ (hrestbound j)
    have hshiftval : wordValue (fun i ↦ afterRow (shifted i))=
        2*(wordValue (fun i : Fin r ↦ mem (x i.succ))*wordValue (fun i ↦ mem (y i))) := by
      rw [hshift,wordValue,Fin.cons_zero]
      change 0+2*wordValue (fun i ↦ mid (rest.word i))=_
      rw [hrest,Nat.zero_add]
    have hpad : (fun i ↦ afterRow (padded i))=
        Fin.append (fun i ↦ afterRow (row.word i)) (fun _ : Fin (r+1) ↦ false) := by
      funext i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp only [padded,Fin.append_left]
      · simpa only [padded,Fin.append_right] using hzpartial
    have hpadval : wordValue (fun i ↦ afterRow (padded i))=
        (mem (x 0)).toNat*wordValue (fun i ↦ mem (y i)) := by
      rw [hpad,wordValue_append,wordValue_zero,Nat.mul_zero,Nat.add_zero,hrow]
    have hadd := ripple_correct (b+(r+1)) (mb+3*b) shifted padded zreg
      hsbound hpbound (hzb.trans_le (by omega)) afterRow
    dsimp only at hadd
    rw [hshiftval,hpadval,hzpartial] at hadd
    have hresult : wordValue (fun i ↦ result (addition.sum i))+
        2^(b+(r+1))*(result addition.carry).toNat=
          wordValue (fun i ↦ mem (x i))*wordValue (fun i ↦ mem (y i)) := by
      change wordValue (fun i ↦ result (addition.sum i))+
        2^(b+(r+1))*(result addition.carry).toNat=
          ((mem (x 0)).toNat+2*wordValue (fun i : Fin r ↦ mem (x i.succ)))*
            wordValue (fun i ↦ mem (y i))
      change wordValue (fun i ↦ result (addition.sum i))+
        2^(b+(r+1))*(result addition.carry).toNat=
          (2*(wordValue (fun i : Fin r ↦ mem (x i.succ))*wordValue (fun i ↦ mem (y i)))+
            (mem (x 0)).toNat*wordValue (fun i ↦ mem (y i)))+0 at hadd
      nlinarith [hadd]
    have hprod : wordValue (fun i ↦ mem (x i))*wordValue (fun i ↦ mem (y i))<
        2^(b+(r+1)) := by
      have hxv := wordValue_bound (fun i ↦ mem (x i))
      have hyv := wordValue_bound (fun i ↦ mem (y i))
      have hh := (Nat.mul_le_mul_right (wordValue (fun i ↦ mem (y i))) hxv.le).trans_lt
        (Nat.mul_lt_mul_of_pos_left hyv (by positivity : 0<2^(r+1)))
      rw [pow_add]
      nlinarith [hh]
    have hcarry : (result addition.carry).toNat=0 := by
      by_contra hh
      have hc : 1≤(result addition.carry).toNat := Nat.one_le_iff_ne_zero.mpr hh
      nlinarith [hresult,hprod]
    rw [hcarry,Nat.mul_zero,Nat.add_zero] at hresult
    dsimp only [multiply]
    rw [run_append,run_append]
    exact hresult

end MindFormal.A695LogicPaper.BooleanArithmetic
