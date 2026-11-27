import MindFormal.Example.A695LogicPaper.TC7Plan
import MindFormal.Example.A695LogicPaper.TC7ReadGeometry

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests

/-- Charging both rows in both arms still leaves strictly more correct
cue support and a strictly wider wrong cue advantage at every common
read time. The correct writer is included in the comparison. -/
theorem retained_read_leads (stop cont : Fin 6 → Fin 6 → ℝ)
    (hs : ∀ i : Fin 6,i.val<3 → ∀ j : Fin 6,j.val<3 →
      |stop i j-armRow false i j| ≤ 4*readStep)
    (hc : ∀ i : Fin 6,i.val<3 → ∀ j : Fin 6,j.val<3 →
      |cont i j-armRow true i j| ≤ 4*readStep) :
    stop 1 2<cont 1 2 ∧ stop 0 2-stop 1 2<cont 0 2-cont 1 2 := by
  have hs0 := abs_le.mp (hs 0 (by decide) 2 (by decide))
  have hs1 := abs_le.mp (hs 1 (by decide) 2 (by decide))
  have hc0 := abs_le.mp (hc 0 (by decide) 2 (by decide))
  have hc1 := abs_le.mp (hc 1 (by decide) 2 (by decide))
  norm_num only [armRow,Bool.false_eq_true,ite_false,ite_true,add_zero] at hs0 hs1 hc0 hc1
  have hg := cue_gain_margins
  dsimp only [readStep] at hs0 hs1 hc0 hc1
  constructor <;> linarith [hg.1,hg.2.1]

end
end MindFormal.A695LogicPaper.TC7
