import MindFormal.Run.WorldProcess
import MindFormal.Example.BaseWitness
import MindFormal.Run.WritingVariation
import Mathlib.Analysis.Calculus.TangentCone.Pi
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- 02.12, 02.20: one content with c(r)=r, beta=1/2, unit rates,
pool floor one, gate 1/4, awareness 1/8 and drive u+q. Every required stochastic band
has its own constant loading e. The other primitives are the admitted base ones. -/
def learnedInstance (e : ℝ) : EquationInstance 1 1 Unit Unit (Fin 3) :=
  { baseInstance e with
    presence := fun r ↦ r ()
    reads := { (baseInstance e).reads with awarenessBar := 1/8 } }

/-- 02.12: the nonnegative trace orthant has unique derivatives at all
its points, including its boundary; this uses the real half-line in each coordinate. -/
theorem learned_orthant_unique : UniqueDiffOn ℝ {r : Unit → ℝ | 0 ≤ r} := by
  simpa only [Set.pi, Set.mem_univ, forall_const, Set.mem_Ici, Pi.le_def, Pi.zero_apply] using
    (UniqueDiffOn.pi (I := Set.univ) (fun (_ : Unit) _ ↦ uniqueDiffOn_Ici (0 : ℝ)))

/-- 02.12: c(r)=r() has constant derivative on its physical domain.
The only premise is that the evaluated trace is nonnegative. -/
theorem learned_presence_derivative (r : Unit → ℝ) (hr : 0 ≤ r) :
    fderivWithin ℝ (fun r : Unit → ℝ ↦ r ()) {r | 0 ≤ r} r =
      ContinuousLinearMap.proj () := by
  exact (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).fderivWithin
    (learned_orthant_unique r hr)

/-- 02.12: bounded-set regularity of the actual presence derivative
is proved from its constant value on the orthant; no derivative certificate is assumed. -/
theorem learned_presence_regular :
    LipschitzOnBalls (fderivWithin ℝ (fun r : Unit → ℝ ↦ r ()) {r | 0 ≤ r})
      {r | 0 ≤ r} := by
  intro R _
  refine ⟨0, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro r hr s hs
  rw [learned_presence_derivative r hr.1, learned_presence_derivative s hs.1]
  simp

/-- 02.12: all primitive regularity of the explicit learning instance,
for any real loading. Only presence differs from the base primitive certificate. -/
theorem learned_regular (e : ℝ) : PresenceIndependentRegularity (learnedInstance e).drift := by
  exact { base_regular e with
    presence := admitted_lipschitz_on_balls (LipschitzWith.eval ()) _ }

/-- 02.12: the learning instance is admitted whenever its loading is
positive. Presence is the nonnegative, monotone, zero-preserving linear trace
read; all other restrictions are inherited unchanged from the explicit base instance. -/
theorem learned_admission (e : ℝ) (he : 0 < e) : InstanceAdmission (learnedInstance e) := by
  exact { base_admission e he with
    regular := learned_regular e
    awareness_nonnegative := by norm_num [learnedInstance]
    presence_differentiable := (ContinuousLinearMap.proj () :
      (Unit → ℝ) →L[ℝ] ℝ).differentiable.differentiableOn
    presence_derivative_lipschitz := learned_presence_regular
    presence_growth := admitted_primitive_growth (LipschitzWith.eval ()) _
    presence_nonnegative := fun r hr ↦ hr ()
    presence_monotone := fun _ _ _ _ h ↦ h ()
    presence_zero := rfl }

/-- 02.12: the learning instance has constant positive-size noises
when e>0; constancy itself is the displayed identity for every real loading. -/
def learnedConstantNoise (e : ℝ) : ConstantInstanceNoise (learnedInstance e) :=
  ⟨baseMatrix e, fun _ ↦ rfl⟩

/-- 02.20: the complete deterministic coefficient data do not depend
on the eventual noise loading; the canonical presence derivative is retained. -/
def learnedDrift : MindDriftData (Fin 1) 1 Unit Unit := (learnedInstance 1).drift

/-- 02.20: full physical regularity, including the actual presence
gradient, is derived from the explicit admitted primitives with no supplied bound. -/
theorem learned_physical_regular : PhysicalCoefficientRegularity learnedDrift := by
  exact canonicalPresence_regular_of_primitives (learnedInstance 1).drift (learned_regular 1)
    learned_presence_regular

end
end MindFormal
