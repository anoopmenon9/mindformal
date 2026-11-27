import MindFormal.Run.Ground
import MindFormal.Tools.A699Shared.CutFiltration

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem clock_originalBasis (G : EquationGround Ω (Fin 3)) :
    BrownianFiltration G.μ G.filtration G.brownian :=
  ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩

/-- Original source increments after a deterministic preparation time.
The experiment retains the complete information at that time. -/
def clockAfterOne (G : EquationGround Ω (Fin 3)) : EquationGround Ω (Fin 3) := by
  let : IsProbabilityMeasure G.μ := G.probability
  let hc := isStoppingTime_const G.filtration (1:ℝ≥0)
  refine ⟨G.μ,G.probability,A699Shared.cutFiltration hc,
    (fun j t ω ↦ G.brownian j (1+t) ω - G.brownian j 1 ω),
    A699Shared.cut_source_brownian (clock_originalBasis G) hc,?_,?_,
    A699Shared.cut_source_future_indep (clock_originalBasis G) hc⟩
  · intro j t
    have he : A699Shared.cutFiltration hc t = G.filtration (1+t) := by
      change (isStoppingTime_const G.filtration (1+t)).measurableSpace = _
      exact IsStoppingTime.measurableSpace_const _ _
    rw [he]
    exact (G.adapted j (1+t)).sub
      ((G.adapted j 1).mono (G.filtration.mono (le_add_of_nonneg_right t.coe_nonneg)))
  · exact G.joint_independent.comp (fun _ (w : ℝ≥0 → ℝ) t ↦ w (1+t)-w 1)
      (fun _ ↦ Measurable.of_eval fun _ ↦
        (measurable_pi_apply _).sub (measurable_pi_apply _))

theorem clockAfterOne_zero (G : EquationGround Ω (Fin 3)) :
    (clockAfterOne G).filtration 0 = G.filtration 1 := by
  change A699Shared.cutFiltration (isStoppingTime_const G.filtration (1:ℝ≥0)) 0 = _
  rw [A699Shared.cutFiltration_zero,IsStoppingTime.measurableSpace_const]

theorem clockAfterOne_complete (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) : CompletedEquationGround (clockAfterOne G) := by
  intro s hs
  rw [clockAfterOne_zero]
  exact G.filtration.mono zero_le _ (hG s hs)

def clockPastBit (G : EquationGround Ω (Fin 3)) (ω : Ω) : Bool :=
  if 0 < G.brownian 0 1 ω then true else false

theorem clockPastBit_measurable (G : EquationGround Ω (Fin 3)) :
    Measurable[(clockAfterOne G).filtration 0] (clockPastBit G) := by
  rw [clockAfterOne_zero]
  exact Measurable.ite
    ((G.adapted 0 1).measurable measurableSet_Ioi) measurable_const measurable_const

/-- Both initial preparations occur with positive probability, proved
from the original Brownian source's nondegenerate Gaussian marginal. -/
theorem clockPastBit_nontrivial (G : EquationGround Ω (Fin 3)) :
    G.μ {ω | clockPastBit G ω = true} ≠ 0 ∧
      G.μ {ω | clockPastBit G ω = false} ≠ 0 := by
  have hp := (G.isBrownian 0).hasLaw_eval 1
  have hv : volume ≪ gaussianReal 0 (1:ℝ≥0) :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero
  constructor
  · intro h
    have he := hp.measure_eq measurableSet_Ioi (p := fun x : ℝ ↦ 0 < x)
    have hs : {ω | clockPastBit G ω = true} = {ω | 0 < G.brownian 0 1 ω} := by
      ext ω
      simp [clockPastBit]
    rw [hs] at h
    have hz : volume (Ioi (0:ℝ)) = 0 := hv (he.symm.trans h)
    simp at hz
  · intro h
    have hs : {ω | G.brownian 0 1 ω < 0} ⊆ {ω | clockPastBit G ω = false} := by
      intro ω hω
      simp only [mem_ofPred_eq,clockPastBit]
      rw [ite_eq_right (not_lt.mpr (le_of_lt hω))]
    have hn := measure_mono_null hs h
    have he := hp.measure_eq measurableSet_Iio (p := fun x : ℝ ↦ x < 0)
    have hz : volume (Iio (0:ℝ)) = 0 := hv (he.symm.trans hn)
    simp at hz

end
end MindFormal.A876HistoryRepair
