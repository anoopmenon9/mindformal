import MindFormal.Example.A640SharedReports.PairFamily

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ}
  {he:0<epsilon} {hn:0<noise} {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ}
  {hB:BrownianFiltration μ ℱ B}

/-- The bank is the actual native II bank acquired from zero, including
the original relation innovations. No reference bank is installed in it. -/
theorem Family.acquired (F:Family floors P Q he hn hB) {ω:Ω} (hw:ω∈F.good) (a:Fin 2):
    (floors a=false → ∀ i j,
      |mindRelation (F.run.path a prepareEnd.toNNReal ω) i j-1/100000| ≤ 11/1000000000) ∧
    (floors a=true → ∀ i j,
      |mindRelation (F.run.path a prepareEnd.toNNReal ω) i j| ≤ 807/1000000000):=by
  have ht:prepareEnd∈Icc (0:ℝ) deadline:=by
    constructor
    · norm_num [prepareEnd]
    · change prepareEnd ≤ (100028/100000:ℝ)
      norm_num [prepareEnd]
  constructor
  · intro ha i j
    have hn:|mindRelation (F.run.path a prepareEnd.toNNReal ω) i j-
        refW (reference F.regulator false a ω) prepareEnd i j| ≤ 1/200000000:=
      (norm_le_pi_norm (F.run.path a prepareEnd.toNNReal ω-
        refState (reference F.regulator false a ω) prepareEnd) (.inl (i,j))).trans
          ((F.certificate ω hw).error_at a false ha ht)
    have hh:=abs_add_le (mindRelation (F.run.path a prepareEnd.toNNReal ω) i j-
      refW (reference F.regulator false a ω) prepareEnd i j)
      (refW (reference F.regulator false a ω) prepareEnd i j-1/100000)
    rw [sub_add_sub_cancel] at hh
    linarith [(preparationA F.regulator a ω).1 i j]
  · intro ha i j
    have hn:|mindRelation (F.run.path a prepareEnd.toNNReal ω) i j-
        refW (reference F.regulator true a ω) prepareEnd i j| ≤ 1/200000000:=
      (norm_le_pi_norm (F.run.path a prepareEnd.toNNReal ω-
        refState (reference F.regulator true a ω) prepareEnd) (.inl (i,j))).trans
          ((F.certificate ω hw).error_at a true ha ht)
    have hh:=abs_add_le (mindRelation (F.run.path a prepareEnd.toNNReal ω) i j-
      refW (reference F.regulator true a ω) prepareEnd i j)
      (refW (reference F.regulator true a ω) prepareEnd i j)
    rw [sub_add_cancel] at hh
    linarith [(preparationB F.regulator a ω).2.1 i j]

end
end MindFormal.A640SharedReports.Source.Pair
