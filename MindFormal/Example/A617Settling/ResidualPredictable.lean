import MindFormal.Example.A617Settling.ResidualJoint
import MindFormal.Example.A617Settling.EvolutionBlocks
import MindFormal.Example.A617Settling.EvolutionDose
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Predictability on the original filtration from every full residual preparation. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
export Evolution (value_block_bound relation_excitation_dose value_excitation_dose)
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_valueFactor_predictable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (η : ℝ) :
    IsStronglyPredictable G.filtration (fun t : ℝ≥0 ↦
      fun ω ↦ valueFactor η (native ε hε G complete s a ω) t) := by
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
  · intro t
    have hs := native_path_adapted ε hε G complete s a t
    have hf : Continuous (fun z : Physical ↦ multiplier η (presence z.val)) := by
      unfold multiplier
      exact Real.continuous_exp.comp
        (((presence_continuous.pow 2).const_mul (-η)).div_const 2)
    have hm := hf.measurable.comp hs
    convert hm.stronglyMeasurable using 1
    funext ω
    simp only [valueFactor, Evolution.state, Evolution.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe]
    rfl
  · intro ω t
    exact ((valueFactor_continuous η (native ε hε G complete s a ω)).comp
      NNReal.continuous_coe).continuousWithinAt


end
end MindFormal.A617Settling.Residual
