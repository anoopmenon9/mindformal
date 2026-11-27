import MindFormal.Example.A617Settling.ResidualInformation
import MindFormal.Tools.GroupsWorld.ProgressiveParameters
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The complete native drift is progressive in its original information.
The extension below is used only to prove measurability and agrees with
the original coefficients at every physical state of the constructed run. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_state_progressive (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    Progressive G.filtration
      (fun t ω ↦ (native ε hε G complete s a ω).state t) := by
  change IsStronglyProgressive G.filtration
    (fun t ω ↦ (native ε hε G complete s a ω).state t)
  apply StronglyAdapted.isStronglyProgressive_of_continuous
  · intro t
    have hm := continuous_subtype_val.measurable.comp
      (native_path_adapted ε hε G complete s a t)
    convert hm.stronglyMeasurable using 1
    funext ω
    simp only [Evolution.state, Evolution.realPath, ContinuousMap.coe_mk,
      Real.toNNReal_coe]
    rfl
  · intro ω
    exact (native ε hε G complete s a ω).state.continuous.comp NNReal.continuous_coe

def nativeDrift (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) (ω : Ω) : PhysicalArray :=
  assembledDrift (coefficients ε) ((native ε hε G complete s a ω).input t)
    ((native ε hε G complete s a ω).pulse t) ((native ε hε G complete s a ω).state t)

theorem nativeDrift_progressive (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    Progressive G.filtration (nativeDrift ε hε G complete s a) := by
  have hd : PhysicalCoefficientRegularity (coefficients ε) :=
    canonicalPresence_regular_of_primitives (coefficients ε)
      (A595Continuing.admission .settling ε hε).regular
      (A595Continuing.admission .settling ε hε).presence_derivative_lipschitz
  have hc := (assembledDrift_localLipschitz (extendMindData (coefficients ε))
    (extendMindData_regular (coefficients ε) hd)).continuous
  have hu := native_input_progressive ε hε G complete s a
  have hq := native_pulse_progressive ε hε G complete s a
  have hx := native_state_progressive ε hε G complete s a
  intro H
  have hm := hc.comp_stronglyMeasurable ((hu H).prodMk ((hq H).prodMk (hx H)))
  convert hm using 1
  funext p
  exact (extendMindData_drift_eq (coefficients ε)
    ((native ε hε G complete s a p.2).input p.1)
    ((native ε hε G complete s a p.2).pulse p.1)
    ((native ε hε G complete s a p.2).state p.1)
    ((native ε hε G complete s a p.2).input_nonneg p.1)
    ((native ε hε G complete s a p.2).pulse_mem p.1) (by
      intro i l
      change 0 ≤ mindTrace ((native ε hε G complete s a p.2).state p.1) i l
      simpa only [Evolution.state, Evolution.realPath, ContinuousMap.coe_mk,
        Real.toNNReal_coe] using
        ((native ε hε G complete s a p.2).path p.1).property.2 i l)).symm

end
end MindFormal.A617Settling.Residual
