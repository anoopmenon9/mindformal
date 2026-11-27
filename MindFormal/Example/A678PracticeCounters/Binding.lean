import MindFormal.Example.A678PracticeCounters.Data

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB}

/-- The entire stopped causal history: every coordinate, sensed input and
both native clock records. There are no queued deliveries in this world. -/
def history (L : r.Regulator) (q : ℝ≥0) (ω : Ω) := fun t : ℝ≥0 ↦
  ((complete L).observed.path () (min t q) ω,
    ((complete L).observed.input (min t q) ω,
      (complete L).observed.records (min t q) ω))

theorem history_measurable (L : r.Regulator) (q : ℝ≥0) : Measurable (history L q) := by
  apply Measurable.of_eval
  intro t
  exact (((complete L).observed.adapted () (min t q)).mono (ℱ.le _)).measurable.prodMk
    (((measurable_progressive_joint (complete L).observed.input_progressive).comp
      (measurable_const.prodMk measurable_id)).prodMk
        (((complete L).observed.measurable_records (min t q)).mono (ℱ.le _) le_rfl))

theorem native_binding (L : r.Regulator) (q : ℝ≥0) :
    A674GeneralNoise.NativeBinding (complete L) (fun _ : Ω ↦ ()) (history L q)
      (fun _ ↦ q) (fun _ ↦ ((5 / 2 : ℝ≥0) : WithTop ℝ≥0))
      (fun _ ↦ ()) true true := by
  apply A674GeneralNoise.native_binding
  · exact ⟨fun _ i ↦ (floor L).activity i,fun _ c ↦ (floor L).upper c,
      fun _ _ _ ↦ (floor L).other _ rfl,fun _ _ _ _ ↦ (floor L).other _ rfl⟩
  · exact measurable_const
  · exact history_measurable L q
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

end
end MindFormal.A678PracticeCounters
