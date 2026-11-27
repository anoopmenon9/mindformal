import MindFormal.Tools.CompanionObservation.Testing

set_option linter.style.header false

namespace MindFormal.CompanionObservation
noncomputable section
open Set MeasureTheory
open scoped ENNReal

/-- The declared initial randomization, before any native search. -/
def preparationCoin (ε : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - ε) • Measure.dirac false + ENNReal.ofReal ε • Measure.dirac true

theorem preparationCoin_probability {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (preparationCoin ε) := by
  constructor
  simp only [preparationCoin, Measure.add_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hε.2]) hε.1]
  norm_num

theorem preparationCoin_true {ε : ℝ} (hε : 0 ≤ ε) :
    (preparationCoin ε).real {true} = ε := by
  simp [preparationCoin, Measure.real, hε]

theorem preparationCoin_false {ε : ℝ} (hε : ε ≤ 1) :
    (preparationCoin ε).real {false} = 1 - ε := by
  simp [preparationCoin, Measure.real, show 0 ≤ 1 - ε by linarith]

theorem preparationCoin_high_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 ≤ ε) :
    ((preparationCoin ε).prod μ).real {p : Bool × Ω | p.1 = true} = ε := by
  have he : {p : Bool × Ω | p.1 = true} = ({true} : Set Bool) ×ˢ univ := by ext p; simp
  rw [he, Measure.real, Measure.prod_prod]
  simp [preparationCoin, hε]

end
end MindFormal.CompanionObservation
