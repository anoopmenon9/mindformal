import MindFormal.Tools.A595Paper.Ports

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open A595Paper
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ : Type*} [Fintype Γ]

def drawPattern (draw : View Γ) (i : Fin (viewCount Γ+4)) : Option (View Γ) :=
  if i=1 ∨ i=2 then some draw
  else if portPattern i=some draw then none else portPattern i

def drawDecode (bit : Bool → Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (i : Fin (viewCount Γ+4)) : Command Γ :=
  if i=1 then .write 1 (bit false)
  else if i=2 then .write 1 (bit true)
  else portCommand start table i

theorem drawDecode_zero (bit : Bool → Γ) (start : Command Γ)
    (table : View Γ → Command Γ) : drawDecode bit start table 0=start := by
  have h01 : (0 : Fin (viewCount Γ+4))≠1 := by
    intro he
    have hh := congrArg Fin.val he
    norm_num [Nat.mod_eq_of_lt (by omega : 1<viewCount Γ+4)] at hh
  have h02 : (0 : Fin (viewCount Γ+4))≠2 := by
    intro he
    have hh := congrArg Fin.val he
    norm_num [Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4)] at hh
  simp only [drawDecode,h01,h02,ite_false,portCommand_zero]

theorem viewPort_reserved (v : View Γ) :
    viewPort v ≠ (0 : Fin (viewCount Γ+4)) ∧ viewPort v ≠ 1 ∧ viewPort v ≠ 2 := by
  have hsize : 4 ≤ viewCount Γ+4 := by omega
  have hv : 4 ≤ (viewPort v).val := by simp [viewPort]
  constructor
  · intro h
    have he := congrArg Fin.val h
    change (viewPort v).val = 0 at he
    have hn : (4 : ℕ) ≤ 0 := he ▸ hv
    norm_num at hn
  · constructor <;> intro h <;> have he := congrArg Fin.val h
    · norm_num [Nat.mod_eq_of_lt (by omega : 1<viewCount Γ+4)] at he
      omega
    · norm_num [Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4)] at he
      omega

theorem drawPattern_eq (draw v : View Γ) (i : Fin (viewCount Γ+4)) :
    drawPattern draw i=some v ↔
      if v=draw then i=1 ∨ i=2 else i=viewPort v := by
  by_cases h : v=draw
  · subst v
    simp only [drawPattern,ite_true]
    split_ifs <;> simp_all
  · simp only [h,ite_false]
    unfold drawPattern
    split_ifs with hi hd
    · simp only [Option.some.injEq]
      constructor
      · exact fun he ↦ (h he.symm).elim
      · intro he
        subst i
        exact ((not_or_intro (viewPort_reserved v).2.1 (viewPort_reserved v).2.2) hi).elim
    · simp only [false_iff]
      intro he
      subst i
      simp only [portPattern_viewPort,Option.some.injEq] at hd
      exact h hd
    · exact portPattern_eq i v

theorem drawDecode_viewPort (bit : Bool → Γ) (start : Command Γ)
    (table : View Γ → Command Γ) (v : View Γ) :
    drawDecode bit start table (viewPort v)=table v := by
  simp only [drawDecode,(viewPort_reserved v).2.1,(viewPort_reserved v).2.2,
    ite_false,portCommand_viewPort]

theorem literal_draw_write (bit : Bool → Γ) (start : Command Γ)
    (table : View Γ → Command Γ) (s : Tape Γ) (b : Bool) :
    let i : Fin (viewCount Γ+4) := if b then 2 else 1
    (s.apply (drawDecode bit start table i)).cells (s.head+offset 1)=bit b := by
  have h12 : (1 : Fin (viewCount Γ+4)) ≠ 2 := by
    intro he
    have hh := congrArg Fin.val he
    norm_num [Nat.mod_eq_of_lt (by omega : 1<viewCount Γ+4),
      Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4)] at hh
  cases b <;> simp [drawDecode,h12.symm,write_glyph]

theorem drawDecode_bit (bit : Bool → Γ) (start : Command Γ)
    (table : View Γ → Command Γ) (b : Bool) :
    drawDecode bit start table (if b then 2 else 1)=.write 1 (bit b) := by
  have h12 : (1 : Fin (viewCount Γ+4))≠2 := by
    intro he
    have hh := congrArg Fin.val he
    norm_num [Nat.mod_eq_of_lt (by omega : 1<viewCount Γ+4),
      Nat.mod_eq_of_lt (by omega : 2<viewCount Γ+4)] at hh
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,drawDecode,
    h12,h12.symm,ite_false,ite_true]

omit [Fintype Γ] in
theorem written_view_ne_draw (draw : View Γ) (bit : Bool → Γ)
    (hbit : ∀ b,bit b≠draw 1) (s : Tape Γ) (b : Bool) :
    (s.apply (.write 1 (bit b))).view≠draw := by
  intro he
  have hh := congrFun he 1
  change (s.apply (.write 1 (bit b))).cells (s.head+offset 1)=draw 1 at hh
  rw [write_glyph] at hh
  exact hbit b hh

end
end MindFormal.A695LogicPaper.PrivatePaper
