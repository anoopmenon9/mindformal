import MindFormal.Example.A617Settling.ObservationContinuity
import MindFormal.Example.A617Settling.VariableCurrent
import MindFormal.Tools.FellerInvariant
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! The actual full-state resolvent is Feller. Its observation is sampled
independently and every physical, pulse, release and bit coordinate is retained. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def resolventUpdate (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (p : A595Continuing.GroupState A × (Ω × ℝ)) : A595Continuing.GroupState A :=
  Residual.fullState ε hε G complete p.1 p.2.2.toNNReal p.2.1

theorem resolventUpdate_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    Measurable (resolventUpdate ε hε G complete) :=
  (variable_update_measurable ε hε G complete).comp
    ((measurable_fst.prodMk
      (((A595Continuing.sourceLaw_empty G).continuousSources_measurable complete).comp
        measurable_snd.fst)).prodMk measurable_snd.snd.real_toNNReal)

def resolventKernel (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    Kernel (A595Continuing.GroupState A) (A595Continuing.GroupState A) :=
  ((Kernel.id : Kernel (A595Continuing.GroupState A) (A595Continuing.GroupState A)).prod
    (Kernel.const _ (G.μ.prod (expMeasure 1)))).map (resolventUpdate ε hε G complete)

instance resolventKernel_markov (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    IsMarkovKernel (resolventKernel ε hε G complete) := by
  let : IsProbabilityMeasure G.μ := G.probability
  exact Kernel.IsMarkovKernel.map _ (resolventUpdate_measurable ε hε G complete)

theorem resolventKernel_apply (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    resolventKernel ε hε G complete s = (G.μ.prod (expMeasure 1)).map
      (fun p ↦ Residual.fullState ε hε G complete s p.2.toNNReal p.1) := by
  let : IsProbabilityMeasure G.μ := G.probability
  rw [resolventKernel, Kernel.map_apply _ (resolventUpdate_measurable ε hε G complete),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (resolventUpdate_measurable ε hε G complete) measurable_prodMk_left]
  rfl

theorem resolventKernel_integral (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (f : A595Continuing.GroupState A →ᵇ ℝ) :
    ∫ y, f y ∂resolventKernel ε hε G complete s =
      ∫ p, f (Residual.fullState ε hε G complete s p.2.toNNReal p.1)
        ∂G.μ.prod (expMeasure 1) := by
  rw [resolventKernel_apply]
  exact integral_map ((resolventUpdate_measurable ε hε G complete).comp
    measurable_prodMk_left).aemeasurable f.continuous.aestronglyMeasurable

theorem resolvent_feller (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (f : A595Continuing.GroupState A →ᵇ ℝ) :
    Continuous (fun s ↦ ∫ y, f y ∂resolventKernel ε hε G complete s) := by
  let : IsProbabilityMeasure G.μ := G.probability
  apply continuous_iff_seqContinuous.mpr
  intro s s₀ hs
  simp_rw [resolventKernel_integral]
  apply tendsto_integral_of_dominated_convergence (fun _ : Ω × ℝ ↦ ‖f‖)
  · intro n
    exact (f.continuous.measurable.comp
      ((resolventUpdate_measurable ε hε G complete).comp
        measurable_prodMk_left)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ (fun p ↦ f.norm_coe_le_norm _)
  · filter_upwards [native_state_converge_exp_product ε hε G complete s s₀ hs] with p hp
    exact f.continuous.tendsto _ |>.comp hp

end
end MindFormal.A617Settling
