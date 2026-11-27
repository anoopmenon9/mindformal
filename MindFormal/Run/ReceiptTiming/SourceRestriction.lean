import MindFormal.Run.ReceiptTiming.Population

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω J K : Type*} [MeasurableSpace Ω]

/-- Select the original coordinates of one person from a common ground.
The filtration and realization measure remain exactly the common ones. -/
def sourceRestriction (G : EquationGround Ω K) (f : J → K) (hf : Function.Injective f) :
    EquationGround Ω J where
  μ := G.μ
  probability := G.probability
  filtration := G.filtration
  brownian := fun j ↦ G.brownian (f j)
  isBrownian := fun j ↦ G.isBrownian (f j)
  adapted := fun j ↦ G.adapted (f j)
  joint_independent := G.joint_independent.precomp hf
  future_independent := by
    intro s
    apply (Indep_iff _ _ _).mpr
    intro a b ha hb
    apply (Indep_iff _ _ _).mp (G.future_independent s) a b ha
    rcases hb with ⟨v,hv,rfl⟩
    let select : (K × ℝ≥0 → ℝ) → (J × ℝ≥0 → ℝ) := fun g p ↦ g (f p.1,p.2)
    have hm : Measurable select := Measurable.of_eval fun p ↦ measurable_pi_apply _
    exact ⟨select ⁻¹' v,hv.preimage hm,rfl⟩

theorem sourceRestriction_completed (G : EquationGround Ω K) (hG : CompletedEquationGround G)
    (f : J → K) (hf : Function.Injective f) :
    CompletedEquationGround (sourceRestriction G f hf) := hG

end
end MindFormal.ReceiptTiming
