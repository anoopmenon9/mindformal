import MindFormal.Example.A617Settling.FullState
import MindFormal.Example.A617Settling.SecondMoments
import MindFormal.Run.A617Settling.StateTopology
import MindFormal.Tools.A617Settling.TightRandom
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Tightness of the actual full-state transition laws from every finite preparation. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem fullState_tight (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    IsTightMeasureSet (Set.range (fun H ↦ G.μ.map (fullState ε hε G complete s H))) := by
  let := G.probability
  let X := fullState ε hε G complete s
  have hm H : Measurable (X H) := fullState_measurable ε hε G complete s H
  obtain ⟨C, hC, hM⟩ := native_population_second_moments ε hε G complete s
  have hphysical (a : A) : IsTightMeasureSet
      (Set.range (fun H ↦ G.μ.map (fun ω ↦ ((X H ω).1 a).1))) := by
    apply tight_physical_coordinates
    intro j
    rw [map_image_range G.μ (fun H ω ↦ ((X H ω).1 a).1) (fun H ↦
      ((measurable_pi_apply a).comp (hm H).fst).fst)
        (fun z : PhysicalState 1 2 Unit Unit ↦ z.val j)
        ((measurable_pi_apply j).comp measurable_subtype_coe)]
    have he (H : ℝ≥0) (ω : Ω) : ((X H ω).1 a).1.val j =
        (native ε hε G complete s a ω).state H j := by
      change ((fullState ε hε G complete s H ω).1 a).1.val j = _
      rw [fullState_physical]
      simp only [Evolution.state, Evolution.realPath, ContinuousMap.coe_mk, Real.toNNReal_coe]
    apply tight_random_second_moments G.μ (fun H ω ↦ ((X H ω).1 a).1.val j)
      (fun H ↦ (measurable_pi_apply j).comp
        (measurable_subtype_coe.comp (((measurable_pi_apply a).comp (hm H).fst).fst))) hC
    · intro H
      simpa only [he] using (hM a j H).1.integrable_sq
    · intro H
      simpa only [he] using (hM a j H).2
  have hpulse (a : A) : IsTightMeasureSet
      (Set.range (fun H ↦ G.μ.map (fun ω ↦ ((X H ω).1 a).2.1))) := by
    apply tight_random_pi G.μ _ (fun H ↦ ((measurable_pi_apply a).comp (hm H).fst).snd.fst)
    intro i
    exact tight_random_bounded G.μ _
      (fun H ↦ (measurable_pi_apply i).comp
        (((measurable_pi_apply a).comp (hm H).fst).snd.fst))
      (Set.Icc 0 (max ((s.1 a).2.1 i)
        ((A595Continuing.groupProgram .settling ε hε G complete 0).pause (a,true)).toNNReal))
      isCompact_Icc (fun H ω ↦ ⟨bot_le, fullState_pulse_bound ε hε G complete s H ω a i⟩)
  have hrelease (a : A) : IsTightMeasureSet
      (Set.range (fun H ↦ G.μ.map (fun ω ↦ ((X H ω).1 a).2.2))) := by
    apply tight_random_pi G.μ _ (fun H ↦ ((measurable_pi_apply a).comp (hm H).fst).snd.snd)
    intro c
    exact tight_random_bounded G.μ _
      (fun H ↦ (measurable_pi_apply c).comp
        (((measurable_pi_apply a).comp (hm H).fst).snd.snd))
      (Set.Icc 0 (max ((s.1 a).2.2 c)
        ((A595Continuing.groupProgram .settling ε hε G complete 0).pause (a,c)).toNNReal))
      isCompact_Icc (fun H ω ↦ ⟨bot_le, fullState_release_bound ε hε G complete s H ω a c⟩)
  apply tight_random_prod G.μ (fun H ω ↦ (X H ω).1) (fun H ω ↦ (X H ω).2)
    (fun H ↦ (hm H).fst) (fun H ↦ (hm H).snd)
  · apply tight_random_pi G.μ _ (fun H ↦ (hm H).fst)
    intro a
    apply tight_random_prod G.μ (fun H ω ↦ ((X H ω).1 a).1)
      (fun H ω ↦ ((X H ω).1 a).2)
      (fun H ↦ ((measurable_pi_apply a).comp (hm H).fst).fst)
      (fun H ↦ ((measurable_pi_apply a).comp (hm H).fst).snd) (hphysical a)
    exact tight_random_prod G.μ _ _
      (fun H ↦ ((measurable_pi_apply a).comp (hm H).fst).snd.fst)
      (fun H ↦ ((measurable_pi_apply a).comp (hm H).fst).snd.snd) (hpulse a) (hrelease a)
  · exact IsTightMeasureSet.of_compactSpace

theorem native_transition_tight (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    IsTightMeasureSet (Set.range (fun H ↦
      (A595Continuing.groupProgram .settling ε hε G complete H).kernel
        (A595Continuing.groupFreshLaw .settling ε hε G complete) s)) := by
  simpa only [fullState_distribution] using fullState_tight ε hε G complete s

end
end MindFormal.A617Settling.Residual
