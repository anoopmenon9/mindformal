import MindFormal.Tools.A641Practice.BernoulliRisk
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

def missingRisk (a b c v w : ℝ) : ℝ := a^2*v+b^2*w+c^2*(v+w-v*w)
def groupRisk (a b c v w D C : ℝ) : ℝ := missingRisk a b c v w+D+C

theorem composition_compare (a b c v w v' w' D C D' C' : ℝ) :
    (groupRisk a b c v' w' D' C'<groupRisk a b c v w D C ↔
      missingRisk a b c v w-missingRisk a b c v' w'>D'+C'-D-C) ∧
    (groupRisk a b c v' w' D' C'=groupRisk a b c v w D C ↔
      missingRisk a b c v w-missingRisk a b c v' w'=D'+C'-D-C) ∧
    (groupRisk a b c v w D C<groupRisk a b c v' w' D' C' ↔
      missingRisk a b c v w-missingRisk a b c v' w'<D'+C'-D-C) := by
  unfold groupRisk
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> constructor <;> intro h <;> linarith

theorem increment_A (a b c v w d : ℝ) :
    missingRisk a b c v w-missingRisk a b c (v-d) w=d*(a^2+c^2*(1-w)) := by
  unfold missingRisk;ring

theorem increment_B (a b c v w d : ℝ) :
    missingRisk a b c v w-missingRisk a b c v (w-d)=d*(b^2+c^2*(1-v)) := by
  unfold missingRisk;ring

theorem replacement_increment (a b c v w d e : ℝ) :
    missingRisk a b c v w-missingRisk a b c (v-d) (w+e)=
      d*(a^2+c^2*(1-w))-e*(b^2+c^2*(1-v))-c^2*d*e := by
  unfold missingRisk;ring

theorem extra_useful (a b c v w d D C D' C' : ℝ) :
    groupRisk a b c (v-d) w D' C'<groupRisk a b c v w D C ↔
      D'+C'-D-C<d*(a^2+c^2*(1-w)) := by
  have hi := increment_A a b c v w d
  unfold groupRisk
  constructor <;> intro h <;> linarith

end
end MindFormal.A640SharedReports
