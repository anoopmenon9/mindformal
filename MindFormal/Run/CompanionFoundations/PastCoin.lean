import MindFormal.Run.Ground
import MindFormal.Tools.A699Shared.CutFiltration
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Unit)

theorem originalBasis : BrownianFiltration G.μ G.filtration G.brownian :=
  ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩

/-- Elapsed time after the deterministic unit cut uses the same original
source increments and the complete original information at that cut. -/
def afterOne : EquationGround Ω Unit := by
  let : IsProbabilityMeasure G.μ := G.probability
  let hc := isStoppingTime_const G.filtration (1 : ℝ≥0)
  refine ⟨G.μ, G.probability, A699Shared.cutFiltration hc,
    (fun j t ω ↦ G.brownian j (1 + t) ω - G.brownian j 1 ω),
    A699Shared.cut_source_brownian (originalBasis G) hc, ?_, ?_,
    A699Shared.cut_source_future_indep (originalBasis G) hc⟩
  · intro j t
    have he : A699Shared.cutFiltration hc t = G.filtration (1 + t) := by
      change (isStoppingTime_const G.filtration (1 + t)).measurableSpace = _
      exact IsStoppingTime.measurableSpace_const _ _
    rw [he]
    exact (G.adapted j (1 + t)).sub
      ((G.adapted j 1).mono (G.filtration.mono (le_add_of_nonneg_right t.coe_nonneg)))
  · exact G.joint_independent.comp (fun _ (w : ℝ≥0 → ℝ) t ↦ w (1 + t) - w 1)
      (fun _ ↦ Measurable.of_eval fun _ ↦
        (measurable_pi_apply _).sub (measurable_pi_apply _))

theorem afterOne_zero : (afterOne G).filtration 0 = G.filtration 1 := by
  change A699Shared.cutFiltration (isStoppingTime_const G.filtration (1 : ℝ≥0)) 0 = _
  rw [A699Shared.cutFiltration_zero, IsStoppingTime.measurableSpace_const]

theorem afterOne_complete (hG : CompletedEquationGround G) :
    CompletedEquationGround (afterOne G) := by
  intro s hs
  rw [afterOne_zero]
  exact G.filtration.mono zero_le _ (hG s hs)

def pastCoin : Set Ω := {ω | 0 < G.brownian () 1 ω}

theorem pastCoin_measurable : MeasurableSet[(afterOne G).filtration 0] (pastCoin G) := by
  rw [afterOne_zero]
  exact (measurableSet_Ioi.preimage (G.adapted () 1).measurable)

theorem pastCoin_mass : G.μ (pastCoin G) ≠ 0 ∧ G.μ (pastCoin G)ᶜ ≠ 0 := by
  have hp := (G.isBrownian ()).hasLaw_eval 1
  have hv : volume ≪ gaussianReal 0 (1 : ℝ≥0) :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero
  constructor
  · intro h
    have he := hp.measure_eq measurableSet_Ioi (p := fun x : ℝ ↦ 0 < x)
    have hn : gaussianReal 0 (1 : ℝ≥0) (Ioi 0) = 0 := he.symm.trans h
    have hz : volume (Ioi (0 : ℝ)) = 0 := hv hn
    simp at hz
  · intro h
    have hs : {ω | G.brownian () 1 ω < 0} ⊆ (pastCoin G)ᶜ := by
      intro ω hω
      have hh : G.brownian () 1 ω < 0 := hω
      exact not_lt.mpr hh.le
    have hn := measure_mono_null hs h
    have he := hp.measure_eq measurableSet_Iio (p := fun x : ℝ ↦ x < 0)
    have hz : volume (Iio (0 : ℝ)) = 0 := hv (he.symm.trans hn)
    simp at hz

/-- The new ground uses precisely the original increments. -/
theorem afterOne_original (t : ℝ≥0) (ω : Ω) :
    (afterOne G).brownian () t ω = G.brownian () (1 + t) ω - G.brownian () 1 ω := rfl

end
end MindFormal.CompanionFoundations
