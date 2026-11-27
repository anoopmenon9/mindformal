import MindFormal.Chapters.Ch17.A640Standards.LoadScope

set_option linter.style.header false

namespace MindFormal.A640Standards.HeldPool.Load
noncomputable section
open Set
open scoped NNReal ENNReal

/-- The evaluated logical boundary uses the actual clipped comparison
for all outward loads, including loads beyond its positive branch. -/
@[clause "19.63" 3]
theorem result_logic_exit_value_19_63_3_L641 {a : ℝ} (ha : 0 < a)
    (positive : 0 < (1 / 2 : ℝ) / (1 / 10 + a) - 16 / 5) :
    FirstExit.outward (fun l ↦ rise 1 3 * a ≤
      activity (1 / 10) (pool l) (rise 1 3) (1 / 2)) =
        (↑(NNReal.mk ((1 / 2 : ℝ) / (1 / 10 + a) - 16 / 5) positive.le) : ℝ≥0∞) := by
  apply FirstExit.cutoff
  intro l _
  exact result_logic_19_63_3_L641 ha l

/-- At the utility tie, the lower-index rival wins. This preserves the
strict winner interval while its infimum is the displayed common root. -/
@[clause "19.63" 3]
theorem result_utility_exit_value_19_63_3_L641 {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) (1 / 100)) :
    FirstExit.outward (fun l ↦ ∃ t ≤ (3 : ℝ), FirstAt
      (fun j ↦ referenceActivity 1 (max (Worked.exampleSupport j / pool l - 1 / 10) 0) 0)
      (raceNeed d) t 1) =
        (↑(NNReal.mk ((4 / 5 : ℝ) - 60 * d) (by linarith [hd.2])) : ℝ≥0∞) := by
  apply FirstExit.cutoff_strict
  intro l _
  exact result_full_utility_19_63_3_L641 l.property hd

end
end MindFormal.A640Standards.HeldPool.Load
