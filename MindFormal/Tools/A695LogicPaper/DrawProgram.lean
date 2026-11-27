import MindFormal.Tools.A695LogicPaper.DrawPorts
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open A595Paper MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ : Type*} [Fintype Γ]

/-- The ideal privately randomized program has the same fixed local table
and two literal bit writes as the physical mind. Randomness is used only at
a marked Draw view; ordinary paper and all previous bits persist. -/
def idealTape (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
    (start : Command Γ) (table : View Γ → Command Γ) (bits : ℕ → Bool) : ℕ → Tape Γ
  | 0 => initial.apply start
  | k+1 =>
    let s := idealTape initial draw bit start table bits k
    if s.view=draw then s.apply (.write 1 (bit (bits k))) else s.apply (table s.view)

def idealLabel (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
    (start : Command Γ) (table : View Γ → Command Γ) (bits : ℕ → Bool) :
    ℕ → Fin (viewCount Γ+4)
  | 0 => 0
  | k+1 =>
    if (idealTape initial draw bit start table bits k).view=draw
    then if bits k then 2 else 1
    else viewPort (idealTape initial draw bit start table bits k).view

theorem ideal_step (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
    (start : Command Γ) (table : View Γ → Command Γ) (bits : ℕ → Bool) (k : ℕ) :
    (idealTape initial draw bit start table bits k).apply
      (drawDecode bit start table (idealLabel initial draw bit start table bits (k+1)))=
      idealTape initial draw bit start table bits (k+1) := by
  change (idealTape initial draw bit start table bits k).apply
    (drawDecode bit start table
      (if (idealTape initial draw bit start table bits k).view=draw
       then if bits k then 2 else 1
       else viewPort (idealTape initial draw bit start table bits k).view))=_
  rw [idealTape]
  by_cases hd : (idealTape initial draw bit start table bits k).view=draw
  · simp only [hd,ite_true,drawDecode_bit]
  · simp only [hd,ite_false,drawDecode_viewPort]

omit [Fintype Γ] in
theorem ideal_tape_prefix (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
    (start : Command Γ) (table : View Γ → Command Γ)
    (u v : ℕ → Bool) (k : ℕ) (he : ∀ j<k,u j=v j) :
    idealTape initial draw bit start table u k=idealTape initial draw bit start table v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := ih (fun j hj ↦ he j (by omega))
    simp only [idealTape,hp,he k (by omega)]

def truncateBits (k : ℕ) (bits : Fin k → Bool) (j : ℕ) : Bool :=
  if h : j<k then bits ⟨j,h⟩ else false

omit [Fintype Γ] in
/-- Every statistic of the ideal paper at stage k is measurable in the
first k bits. The infinite tape introduces no unproved measurability premise:
the program has only finitely many bit histories before this stage. -/
theorem measurable_ideal_read {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
    (start : Command Γ) (table : View Γ → Command Γ) (bits : ℕ → Ω → Bool)
    (k : ℕ) (hbits : ∀ j<k,Measurable (bits j)) (read : Tape Γ → Y) :
    Measurable (fun ω ↦ read (idealTape initial draw bit start table (fun j ↦ bits j ω) k)) := by
  let F := fun p : Fin k → Bool ↦
    read (idealTape initial draw bit start table (truncateBits k p) k)
  have hF : Measurable F := measurable_of_finite _
  have hp : Measurable (fun ω (j : Fin k) ↦ bits j.val ω) :=
    Measurable.of_eval fun j ↦ hbits j.val j.isLt
  convert hF.comp hp using 1
  funext ω
  change read (idealTape initial draw bit start table (fun j ↦ bits j ω) k)=
    read (idealTape initial draw bit start table (truncateBits k (fun j ↦ bits j.val ω)) k)
  congr 1
  apply ideal_tape_prefix
  intro j hj
  simp only [truncateBits,dite_eq_left hj]

end
end MindFormal.A695LogicPaper.PrivatePaper
