import MindFormal.Chapters.Ch07Concepts.A699Shared.SeedPrograms
import MindFormal.Example.A699Shared.UniformSeedTargets
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SeedComparisons
noncomputable section
open Set AstraCarried ConceptPreparation
open scoped BigOperators

def helpLo (high : Bool) : Fin 3 → ℝ := if high then ![3/100,3/100,-1] else -1
def helpHi (high : Bool) : Fin 3 → ℝ := if high then 2 else ![2,1/55,2]
def harmLo (high : Bool) : Fin 4 → ℝ := if high then ![3/100,-1,-1,-1] else ![-1,-1,3/100,-1]
def harmHi (high : Bool) : Fin 4 → ℝ := if high then ![2,2,1/55,2] else 2

/-- The complete helping pool has a strict recipient gap, and the
already-aware first whole has a simultaneous retention margin. -/
theorem help_target_centers (high : Bool) (i : Fin 3) :
    heldTarget helpBank 0 (helpStart high 0) i ∈ Ioo (helpLo high i) (helpHi high i) := by
  cases high <;> fin_cases i <;>
    norm_num [heldTarget,normalizedTarget,pool,helpBank,helpStart,helpLo,helpHi,Fin.sum_univ_three]

/-- In the two learned pairs the same pool reverses the recipient's
direction while retaining the already-aware stronger first whole. -/
theorem harm_target_centers (high : Bool) (i : Fin 4) :
    heldTarget harmfulBank 0 (harmStart high 0) i ∈ Ioo (harmLo high i) (harmHi high i) := by
  cases high <;> fin_cases i <;>
    norm_num [heldTarget, normalizedTarget, pool, harmfulBank, harmBank, harmStart, harmLo,
      harmHi, Fin.sum_univ_four]

end
end MindFormal.A699Shared.SeedComparisons
