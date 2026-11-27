import MindFormal.Tools.A617Judgment.EpisodeEulerConvergence
import LevyStochCalc.Poisson.CompensatedDensityLimit
set_option linter.style.header false

/-! The domination variable for the actual finite-horizon Poisson sums
has a derived second moment, and hence a first moment. -/
namespace MindFormal.A617Judgment.Episodes.Euler
noncomputable section
open MeasureTheory ProbabilityTheory Set
open LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open scoped ENNReal
variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure M} [IsFiniteMeasure ν]

def envelope (N : PoissonRandomMeasure P ν) (b t : ℝ) (ω : Ω) : ℝ :=
  b*((N.N ω (past t)).toReal+(referenceIntensity ν (past t)).toReal)

theorem count_memLp (N : PoissonRandomMeasure P ν) (t : ℝ) :
    MemLp (fun ω ↦ (N.N ω (past t)).toReal) 2 P := by
  have hf : referenceIntensity ν (past t) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using
      (measure_ne_top ((referenceIntensity ν).restrict (past t)) univ)
  have hm : MeasurableSet (past t : Set (ℝ × M)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  apply (memLp_two_iff_integrable_sq (N.measurable_eval hm).ennreal_toReal.aestronglyMeasurable).mpr
  let m := (referenceIntensity ν (past t)).toReal
  have h1 := compensated_sq_integrable N hm hf
  have h2 := (compensated_integrable N hm hf).const_mul (2*m)
  have hh := (h1.add h2).add (integrable_const (m ^ 2))
  have he : (fun ω ↦ (N.N ω (past t)).toReal ^ 2) =
      (fun ω ↦ (N.compensated (past t) ω) ^ 2+2*m*N.compensated (past t) ω+m ^ 2) := by
    funext ω
    dsimp [PoissonRandomMeasure.compensated,m]
    ring
  rw [he]
  exact hh

theorem envelope_memLp (N : PoissonRandomMeasure P ν) (b t : ℝ) :
    MemLp (envelope N b t) 2 P :=
  ((count_memLp N t).add (memLp_const ((referenceIntensity ν (past t)).toReal))).const_mul b

theorem envelope_integrable (N : PoissonRandomMeasure P ν) (b t : ℝ) :
    Integrable (envelope N b t) P :=
  (envelope_memLp N b t).integrable (by norm_num)

theorem envelope_sq_integrable (N : PoissonRandomMeasure P ν) (b t : ℝ) :
    Integrable (fun ω ↦ (envelope N b t ω) ^ 2) P :=
  (envelope_memLp N b t).integrable_sq

end
end MindFormal.A617Judgment.Episodes.Euler
