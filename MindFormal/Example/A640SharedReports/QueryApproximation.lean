import MindFormal.Example.A640SharedReports.TargetComparison

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option maxRecDepth 4096

namespace MindFormal.A640SharedReports.Source
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def queryWord (P Q:Bool) (i:Fin 3):ℝ:=
  if i=0 then (if P then 1/10 else 0) else if i=1 then (if Q then 1/10 else 0) else 0

def queryFirst (P Q:Bool):Fin 3→ℝ:=fullTarget 1 (queryWord P Q) 0 (fun _ _ ↦ 1/100000)
def querySecond (P Q:Bool):Fin 3→ℝ:=
  fullTarget 1 (queryWord P Q) (queryFirst P Q) (fun _ _ ↦ 1/100000)

theorem query_word_bounds (P Q:Bool) (i:Fin 3):0≤queryWord P Q i ∧ queryWord P Q i≤1/10:=by
  cases P <;> cases Q <;> fin_cases i <;> norm_num [queryWord]

theorem query_second_bounds (P Q:Bool) (i:Fin 3):
    0≤querySecond P Q i ∧ querySecond P Q i≤11/100:=by
  cases P <;> cases Q <;> fin_cases i <;>
    norm_num [querySecond,queryFirst,fullTarget,fullInputs,queryWord,normalizedTarget,pool,Fin.sum_univ_three]

set_option maxHeartbeats 2000000 in
-- Enumerating twelve rational full-pool residuals needs the larger heartbeat allowance.
/-- The full pool's second iterate has a directly checked rational residual,
including its recurrent h input. The rational enumeration needs the larger heartbeat allowance. -/
theorem query_second_residual (P Q:Bool) (i:Fin 3):
    |fullTarget 1 (queryWord P Q) (querySecond P Q) (fun _ _ ↦ 1/100000) i-querySecond P Q i|≤
      15/10000000000:=by
  cases P <;> cases Q <;> fin_cases i <;>
    norm_num [querySecond,queryFirst,fullTarget,fullInputs,queryWord,normalizedTarget,pool,Fin.sum_univ_three]

theorem query_second_conjunction (P Q:Bool):
    ((P && Q) = true → 127/100000000≤querySecond P Q 2) ∧
    ((P && Q) = false → querySecond P Q 2≤74/100000000):=by
  cases P <;> cases Q <;>
    norm_num [querySecond,queryFirst,fullTarget,fullInputs,queryWord,normalizedTarget,pool,Fin.sum_univ_three]

end
end MindFormal.A640SharedReports.Source
