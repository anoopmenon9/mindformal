import MindFormal.Run.Ground
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω J : Type*} [MeasurableSpace Ω]

/-- A bijection of the original independent source basis retains its
Brownian marginals, joint independence, and relative-filtration property. -/
def permutedGround (G : EquationGround Ω J) (e : J ≃ J) : EquationGround Ω J where
  μ := G.μ
  probability := G.probability
  filtration := G.filtration
  brownian := fun j ↦ G.brownian (e j)
  isBrownian := fun j ↦ G.isBrownian (e j)
  adapted := fun j ↦ G.adapted (e j)
  joint_independent := G.joint_independent.precomp e.injective
  future_independent := by
    intro s
    let F := fun z : Ω ↦ fun p : J × ℝ≥0 ↦ G.brownian p.1 (s+p.2) z-G.brownian p.1 s z
    let P := fun f : J × ℝ≥0 → ℝ ↦ fun p : J × ℝ≥0 ↦ f (e p.1,p.2)
    have hP : Measurable P := measurable_pi_iff.mpr (fun p ↦ measurable_pi_apply (e p.1,p.2))
    have hF : Measurable[MeasurableSpace.comap F inferInstance] F := comap_measurable F
    exact indep_of_indep_of_le_right (G.future_independent s) (hP.comp hF).comap_le

theorem permutedGround_completed (G : EquationGround Ω J) (hG : CompletedEquationGround G)
    (e : J ≃ J) : CompletedEquationGround (permutedGround G e) := hG

end
end MindFormal.RetellingSeparation
