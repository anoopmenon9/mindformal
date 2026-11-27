import MindFormal.Example.A617Settling.JointTransition
import MindFormal.Example.A617Settling.Tightness
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Powers of the actual resolvent are mixtures of the original full-state transitions. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def exponentialTime : ProbabilityMeasure ℝ≥0 :=
  ⟨(expMeasure 1).map Real.toNNReal, inferInstance⟩

set_option maxHeartbeats 800000 in
-- The two source orderings are identified by the product swap, retaining the same native update.
theorem resolvent_eq_mixture (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    resolventKernel ε hε G complete =
      SemigroupMixtures.mixture (jointTransition ε hε G complete) exponentialTime := by
  let : IsProbabilityMeasure G.μ := G.probability
  let K := jointTransition ε hε G complete
  ext s E hE
  have hm : Measurable (fun p : Ω × ℝ ↦
      Residual.fullState ε hε G complete s p.2.toNNReal p.1) :=
    (resolventUpdate_measurable ε hε G complete).comp
      (measurable_prodMk_left (x := s))
  rw [resolventKernel_apply, ← Measure.prod_swap (μ := expMeasure 1) (ν := G.μ),
    Measure.map_map hm measurable_swap,
    Measure.map_apply (hm.comp measurable_swap) hE,
    Measure.prod_apply ((hm.comp measurable_swap) hE),
    SemigroupMixtures.mixture_apply,
    Measure.bind_apply hE (SemigroupMixtures.orbit K s).aemeasurable]
  change _ = ∫⁻ t, SemigroupMixtures.orbit K s t E
    ∂(expMeasure 1).map Real.toNNReal
  rw [lintegral_map ((SemigroupMixtures.orbit K s).measurable_coe hE)
    measurable_real_toNNReal]
  apply lintegral_congr
  intro t
  change G.μ {ω | Residual.fullState ε hε G complete s t.toNNReal ω ∈ E} = K (t.toNNReal,s) E
  rw [jointTransition_apply, ← Residual.fullState_distribution,
    Measure.map_apply (Residual.fullState_measurable ε hε G complete s t.toNNReal) hE]
  rfl

theorem resolvent_averages_tight (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    IsTightMeasureSet {η : Measure (A595Continuing.GroupState A) | ∃ n, η =
      (FellerInvariant.average (resolventKernel ε hε G complete)
        ⟨resolventKernel ε hε G complete s, inferInstance⟩ n :
          Measure (A595Continuing.GroupState A))} := by
  have ht : IsTightMeasureSet (range (SemigroupMixtures.orbit
      (jointTransition ε hε G complete) s)) := by
    have he : (SemigroupMixtures.orbit (jointTransition ε hε G complete) s :
        ℝ≥0 → Measure (A595Continuing.GroupState A)) =
        fun H ↦ transition ε hε G complete H s := by
      funext H
      exact jointTransition_apply ε hε G complete H s
    rw [he]
    exact Residual.native_transition_tight ε hε G complete s
  have hh := SemigroupMixtures.averages_tight (jointTransition ε hε G complete)
    (jointTransition_ck ε hε G complete) exponentialTime s ht
  simpa only [resolvent_eq_mixture, SemigroupMixtures.mixture_apply] using hh

theorem exists_resolvent_invariant (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    ∃ π : ProbabilityMeasure (A595Continuing.GroupState A),
      resolventKernel ε hε G complete ∘ₘ (π : Measure (A595Continuing.GroupState A)) = π := by
  let : MetricSpace (A595Continuing.GroupState A) :=
    TopologicalSpace.metrizableSpaceMetric (A595Continuing.GroupState A)
  exact FellerInvariant.exists_invariant _
    ⟨resolventKernel ε hε G complete s, inferInstance⟩
    (FellerInvariant.continuous_step _ (resolvent_feller ε hε G complete))
    (resolvent_averages_tight ε hε G complete s)

end
end MindFormal.A617Settling
