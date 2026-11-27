import MindFormal.Example.A617Settling.CurrentSemigroup
import MindFormal.Example.A617Settling.ResolventFeller
import MindFormal.Tools.A617Settling.SemigroupMixtures
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Joint measurability of the actual transition and its independent exponential mixture. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def jointUpdate (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (p : (ℝ≥0 × A595Continuing.GroupState A) × Ω) : A595Continuing.GroupState A :=
  Residual.fullState ε hε G complete p.1.2 p.1.1 p.2

theorem jointUpdate_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    Measurable (jointUpdate ε hε G complete) :=
  (variable_update_measurable ε hε G complete).comp
    ((measurable_fst.snd.prodMk
      (((A595Continuing.sourceLaw_empty G).continuousSources_measurable complete).comp
        measurable_snd)).prodMk measurable_fst.fst)

def jointTransition (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    Kernel (ℝ≥0 × A595Continuing.GroupState A) (A595Continuing.GroupState A) :=
  ((Kernel.id : Kernel (ℝ≥0 × A595Continuing.GroupState A)
    (ℝ≥0 × A595Continuing.GroupState A)).prod (Kernel.const _ G.μ)).map
      (jointUpdate ε hε G complete)

instance jointTransition_markov (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    IsMarkovKernel (jointTransition ε hε G complete) := by
  let : IsProbabilityMeasure G.μ := G.probability
  exact Kernel.IsMarkovKernel.map _ (jointUpdate_measurable ε hε G complete)

theorem jointTransition_apply (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (t : ℝ≥0) (s : A595Continuing.GroupState A) :
    jointTransition ε hε G complete (t,s) = transition ε hε G complete t s := by
  let : IsProbabilityMeasure G.μ := G.probability
  rw [jointTransition, Kernel.map_apply _ (jointUpdate_measurable ε hε G complete),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (jointUpdate_measurable ε hε G complete) measurable_prodMk_left]
  exact Residual.fullState_distribution ε hε G complete s t

theorem jointTransition_ck (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (t u : ℝ≥0) (s : A595Continuing.GroupState A) :
    jointTransition ε hε G complete (t+u,s) =
      SemigroupMixtures.slice (jointTransition ε hε G complete) u ∘ₘ
        jointTransition ε hε G complete (t,s) := by
  have hs : SemigroupMixtures.slice (jointTransition ε hε G complete) u =
      transition ε hε G complete u := by
    ext x : 1
    exact jointTransition_apply ε hε G complete u x
  rw [hs, jointTransition_apply, jointTransition_apply]
  exact transition_add ε hε G complete t u s

end
end MindFormal.A617Settling
