import MindFormal.Example.A699Shared.CommonWitness
import MindFormal.Run.A699Shared.PhysicalScalarGlobal
import MindFormal.Tools.A699Shared.BoundedTargetLoss
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- An admitted, fully constructed compatible G04 family with all three
required original innovation groups positive and every writer continuing.
For every positive requirement its actual activity falls below it
arbitrarily late, almost surely; the full target ceiling is derived from
the assembled pool. No successful coupling or exit law is a premise. -/
theorem ae_activity_loss (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂G.μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0, s ≤ t ∧
      mindActivity ((global P G hG ω).state t) i < α := by
  let : IsProbabilityMeasure G.μ := G.probability
  apply ae_bounded_target_loss (brownian_law P G hG) (brownian_measurable P G hG)
    (brownian_continuous P G hG) P.activity.ν_pos.le P.G_pos.ne' hα
    (fun t ω ↦ mindActivity ((global P G hG ω).state t) i)
    (fun t ω ↦ physicalGlobalTarget (global P G hG ω) i t)
    (fun ω ↦ physicalGlobalActivity_continuous (global P G hG ω) i)
    (d := 1 - P.activity.g)
  · filter_upwards [ae_fields P G hG, ae_brownian_original P G hG] with ω hw hb H
    let R := global P G hG ω
    have hx := physical_global_scalar R i H
    have hdr : restrictScalar H (fun t ↦ R.driver t (.inr (.inl i)))
          ((continuous_apply _).comp R.driver.continuous) =
        restrictScalar H (fun t ↦ P.G * brownian P G hG t ω)
          ((brownian_continuous P G hG ω).const_mul P.G) := by
      ext t
      change R.driver t.val.toNNReal (.inr (.inl i)) = P.G * brownian P G hG t.val.toNNReal ω
      rw [hw.1, loading_formula, hb]
      rfl
    rwa [hdr] at hx
  · exact .of_forall fun ω t ↦
      (assembledTarget_bounds (global P G hG ω).data ((global P G hG ω).input t)
        ((global P G hG ω).pulse t) ((global P G hG ω).state t) i).2.le

/-- The constructed family repeatedly becomes available and subsequently
loses the requirement. Thus the perpetual limitation is not explained by
an initially unavailable item that never returns. Sol may use the explicit
`settings` together with its proved admission and complete-run theorem. -/
theorem ae_recurrent_activity (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂G.μ, ∀ m : ℕ, ∃ u v : ℝ≥0, (m : ℝ≥0) ≤ u ∧ u < v ∧
      α < mindActivity ((global P G hG ω).state u) i ∧
      mindActivity ((global P G hG ω).state v) i < α := by
  filter_upwards [ae_activity_upcross P G hG i α, ae_activity_loss P G hG i hα]
    with ω hu hv m
  obtain ⟨u, hmu, huα⟩ := hu m
  obtain ⟨v, huv, hvα⟩ := hv u
  have hne : u ≠ v := by intro he; subst v; exact (not_lt_of_ge huα.le) hvα
  exact ⟨u, v, hmu, lt_of_le_of_ne huv hne, huα, hvα⟩

/-- The explicit admitted full-learning family has zero probability of
perpetual holding from any finite start, including a random first encoding.
The positive activity, relation and value innovations are kept fixed. -/
theorem perpetual_witness (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {α : ℝ} (hα : 0 < α) (i : Fin 2) :
    InstanceAdmission (mind settings) ∧
    (data settings G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
    G.μ {ω | ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t →
      α ≤ mindActivity ((global settings G hG ω).state t) i} = 0 := by
  refine ⟨admission settings, common_complete_run settings G hG, ?_⟩
  have hae : ∀ᵐ ω ∂G.μ, ¬ ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t →
      α ≤ mindActivity ((global settings G hG ω).state t) i := by
    filter_upwards [ae_activity_loss settings G hG i hα] with ω hω
    rintro ⟨s, hs⟩
    obtain ⟨t, hst, ht⟩ := hω s
    exact (not_lt_of_ge (hs t hst)) ht
  simpa only [not_not] using ae_iff.mp hae

end
end MindFormal.A699Shared.CommonNoise
