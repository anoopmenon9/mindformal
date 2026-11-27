import MindFormal.Run.A640Standards.FiniteQuotient

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards.NativeRows.SolvedQuotient
noncomputable section
open Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {X Y I R : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  {κ : Kernel X Y} [IsMarkovKernel κ] (q : SolvedQuotient (I := I) (R := R) κ)
  (v : I → ℝ) (hv : ∑ i, v i = 1)
  (simple : ∀ z, q.matrix *ᵥ z = z → ∃ c, z = fun _ ↦ c)

omit [Fintype R] [MeasurableSingletonClass R] [IsMarkovKernel κ] in
/-- The constructed representative lift has the stationary finite cell
law. This makes no assertion of stationarity on the whole entering space. -/
theorem entering_cell : (q.entering v hv simple).map q.cell =
    (q.invariant v hv simple).toMeasure := by
  rw [entering, Measure.map_map q.cell_measurable (measurable_of_countable q.representative)]
  have he : q.cell ∘ q.representative = id := funext q.cell_representative
  rw [he, Measure.map_id]

omit [Fintype R] [MeasurableSingletonClass R] in
/-- The full sufficient joint kernel sends the constructed entering
law back to the same finite cell law, while retaining every queried mark. -/
theorem next_cell : (κ ∘ₘ q.entering v hv simple).map (fun y ↦ q.cell (q.next y)) =
    (q.invariant v hv simple).toMeasure := by
  let f : Y → I := fun y ↦ q.cell (q.next y)
  have hm : Measurable f := q.cell_measurable.comp q.next_measurable
  apply Measure.ext_of_measureReal_singleton
  intro j
  rw [map_measureReal_apply hm (measurableSet_singleton j)]
  have point (x : X) : NativeRows.row κ f (fun i ↦ decide (i = j)) x =
      q.matrix (q.cell x) j := by
    have hpair : Measurable (fun y ↦ (q.cell (q.next y), q.read y)) :=
      hm.prodMk q.read_measurable
    have hg : Measurable (fun z : I × R ↦ if z.1 = j then (1 : ℝ) else 0) :=
      (measurable_of_countable (fun i : I ↦ if i = j then (1 : ℝ) else 0)).comp
        measurable_fst
    have he := integral_map hpair.aemeasurable hg.aestronglyMeasurable (μ := κ x)
    rw [q.joint, MarkedMass.ofLaw_integral (q.solved (q.cell x)) Prod.fst
      measurable_fst (fun i : I ↦ if i = j then (1 : ℝ) else 0)] at he
    simpa [NativeRows.row, f, matrix, mul_ite] using he.symm
  have he := NativeRows.accepted_integral κ (q.entering v hv simple) f hm
    (fun i ↦ decide (i = j))
  have hi : (κ ∘ₘ q.entering v hv simple).real (f ⁻¹' {j}) =
      ∫ x, NativeRows.row κ f (fun i ↦ decide (i = j)) x ∂q.entering v hv simple := by
    simpa [NativeRows.law, MarkedMass.accepted, MarkedMass.ofLaw] using he
  rw [hi]
  simp_rw [point]
  rw [entering, integral_map (f := fun x : X ↦ q.matrix (q.cell x) j)
    (measurable_of_countable q.representative).aemeasurable
    ((measurable_of_countable (fun i ↦ q.matrix i j)).comp
      q.cell_measurable).aestronglyMeasurable, PMF.integral_eq_sum]
  simp_rw [q.cell_representative, q.invariant_real, smul_eq_mul]
  have hs := congrFun
    (QuotientMatrix.stationary_formula q.matrix v q.matrix_stochastic hv simple).2.2.1 j
  change (∑ i, QuotientMatrix.stationary q.matrix v i * q.matrix i j) = _
  rw [show (∑ i, QuotientMatrix.stationary q.matrix v i * q.matrix i j) =
    QuotientMatrix.stationary q.matrix v j from hs]
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j),
    q.invariant_real]

end
end MindFormal.A640Standards.NativeRows.SolvedQuotient
