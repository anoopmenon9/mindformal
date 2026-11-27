import MindTag
import MindFormal.Run.A695LogicPaper.Familiarity
import MindFormal.Chapters.Ch11.ToldProblemAlgebra

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper
noncomputable section

/-- GI3.1 charges the complete own-support change against the added pool.
Rectification can flatten a gain; no familiarity sign is assumed from a
word label or an acquired link alone. -/
theorem familiarity_support {z P own other : ℝ} (hP : 0 < P)
    (hnew : 0 < P+own+other) :
    (z+own)/(P+own+other)-z/P=
      ((P-z)*own-z*other)/(P*(P+own+other)) ∧
    (z/P < (z+own)/(P+own+other) ↔ z*other < (P-z)*own) := by
  have hid : (z+own)/(P+own+other)-z/P=
      ((P-z)*own-z*other)/(P*(P+own+other)) := by field_simp; ring
  refine ⟨hid,?_⟩
  rw [← sub_pos,hid,div_pos_iff_of_pos_right (mul_pos hP hnew)]
  exact sub_pos

/-- The full PI11 scope supplies acquired life/language routes, complete
response margins and preparation laws. The finite native certificate
transfers the separate agreement and justification reads, including the
held comparison's calibrated contrast. No native winner is supplied. -/
@[clause "25.6" 7]
theorem result_25_6_7_L696 :
    (type_of% @familiarity_support) ∧
    (type_of% @MixedReportPreparation.realization) ∧
    (type_of% @familiarity_budget) ∧
    (type_of% @familiarity_separation) ∧
    (type_of% @familiar_corner) ∧
    (type_of% @Page.held_premise_fraction) ∧
    (type_of% @Page.reference_table) :=
  ⟨@familiarity_support,@MixedReportPreparation.realization,@familiarity_budget,
    @familiarity_separation,@familiar_corner,@Page.held_premise_fraction,@Page.reference_table⟩

end
end MindFormal.A695LogicPaper
