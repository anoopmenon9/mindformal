import MindFormal.Chapters.Ch16.A695LogicPaper.DrawPrepared
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawDesign
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open A595Paper

/-- Three fixed glyphs suffice for a literal Draw preparation. Both written
bits leave the marked view and therefore enable the ordinary interpreter. -/
theorem draw_preparation_nonempty :
    ∃ (initial : Tape (Fin 3)) (draw : View (Fin 3)) (bit : Bool → Fin 3)
      (start : Command (Fin 3)),
      (initial.apply start).view=draw ∧ bit false≠bit true ∧ ∀ b,bit b≠draw 1 := by
  refine ⟨⟨fun _ ↦ 0,0⟩,fun _ ↦ 0,(fun b ↦ if b then 2 else 1),.write 1 0,?_,?_,?_⟩
  · funext i
    simp [Tape.view,Tape.apply]
  · decide
  · intro b
    cases b <;> decide

/-- The existential family and its full original-run operation are one
contract: a finite fixed admitted mind, strictly positive finite parameters,
the native prepared first act, a fresh fair comparison bit, the priced actual
winner/exit coupling, and reception of that actual winner on the literal tape. -/
theorem native_draw_construction :
    (type_of% @draw_preparation_nonempty) ∧
    (type_of% @choose_draw_parameters) ∧
    (type_of% @mind_admitted) ∧
    (type_of% @prepared_native_draw) :=
  ⟨draw_preparation_nonempty,@choose_draw_parameters,@mind_admitted,@prepared_native_draw⟩

end
end MindFormal.A695LogicPaper.PrivatePaper

namespace MindFormal.A695LogicPaper

/-- 19.59.1. The prepared CR0.1 family has a fixed finite Draw repertoire
and fixed positive admitted parameters. Its competing activities produce the
next actual V bit-writing command; the world receives that command literally.
The approximately fair assertion is the complete own-run coupling, with its
exit failure included. No winner, exact fair native histogram, reset, random
integer, or world calculation is supplied. -/
@[clause "19.59" 1]
theorem result_19_59_1_L696 : type_of% @PrivatePaper.native_draw_construction :=
  @PrivatePaper.native_draw_construction

end MindFormal.A695LogicPaper
