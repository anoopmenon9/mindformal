import MindFormal.Tools.A617Judgment.EpisodeUniformization
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Constructions.Pi
set_option linter.style.header false

/-! An explicit finite mark law for the uniformized episode chain. A mark
specifies the next port for each possible current port; its coordinate laws
are the derived stochastic transition rows. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

namespace Generator
variable (G : Generator I) (q : ℝ) (hq : 0 < q) (hcap : ∀ i, -q ≤ G.Q i i)

def rowMass (i : I) : PMF I :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (G.transition q i j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ G.transition_nonneg hq hcap i j),
      G.transition_sum,ENNReal.ofReal_one])

def rowLaw (i : I) : Measure I := (G.rowMass q hq hcap i).toMeasure

instance rowLaw_probability (i : I) : IsProbabilityMeasure (G.rowLaw q hq hcap i) :=
  inferInstanceAs (IsProbabilityMeasure (G.rowMass q hq hcap i).toMeasure)

def markLaw : Measure (I → I) := Measure.pi (G.rowLaw q hq hcap)

instance markLaw_probability : IsProbabilityMeasure (G.markLaw q hq hcap) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (G.rowLaw q hq hcap)))

theorem rowLaw_singleton (i j : I) :
    G.rowLaw q hq hcap i {j} = ENNReal.ofReal (G.transition q i j) := by
  simp [rowLaw,rowMass]

omit [MeasurableSingletonClass I] in
theorem markLaw_eval (i : I) :
    (G.markLaw q hq hcap).map (Function.eval i) = G.rowLaw q hq hcap i :=
  (measurePreserving_eval (G.rowLaw q hq hcap) i).map_eq

theorem markLaw_transition (i j : I) :
    G.markLaw q hq hcap {m | m i = j} = ENNReal.ofReal (G.transition q i j) := by
  have hh := congrArg (fun μ : Measure I ↦ μ {j}) (G.markLaw_eval q hq hcap i)
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton j),
    G.rowLaw_singleton] at hh
  exact hh

theorem integral_rowLaw (f : I → ℝ) (i : I) :
    (∫ j, f j ∂G.rowLaw q hq hcap i) = ∑ j, G.transition q i j*f j := by
  rw [rowLaw,PMF.integral_eq_sum]
  simp only [rowMass,PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (G.transition_nonneg hq hcap i _),smul_eq_mul]

theorem integral_markLaw (f : I → ℝ) (i : I) :
    (∫ m, f (m i) ∂G.markLaw q hq hcap) = ∑ j, G.transition q i j*f j := by
  rw [← G.integral_rowLaw q hq hcap f i]
  rw [← G.markLaw_eval q hq hcap i]
  exact (integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable).symm

/-- The mark average is the original generator, with exactly the source
clock-rate multiplier; no desired filtered martingale enters this identity. -/
theorem mark_generator (f : I → ℝ) (i : I) :
    q*((∫ m, f (m i) ∂G.markLaw q hq hcap)-f i) = (G.Q *ᵥ f) i := by
  rw [G.integral_markLaw]
  exact G.generator_transition (ne_of_gt hq) f i

end Generator
end
end MindFormal.A617Judgment.Episodes
