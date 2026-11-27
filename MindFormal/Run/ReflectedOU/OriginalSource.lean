import MindFormal.Run.Ground
import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReflectedOU
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A coordinate of the original independent basis retains the ground's
relative-filtration future-increment law. No coordinate-noise independence
assumption is added to the constructed mind. -/
theorem original_source {Ω J : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω J) (j : J) :
    BrownianFiltration G.μ G.filtration (fun _ : Unit ↦ G.brownian j) := by
  let := G.probability
  refine ⟨fun _ ↦ G.isBrownian j,fun _ ↦ G.adapted j,
    iIndepFun.of_subsingleton,fun s ↦ ?_⟩
  apply indep_of_indep_of_le_right (G.future_independent s)
  have hm : Measurable (fun f : J × ℝ≥0 → ℝ ↦ fun p : Unit × ℝ≥0 ↦ f (j,p.2)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  change MeasurableSpace.comap ((fun f : J × ℝ≥0 → ℝ ↦
    fun p : Unit × ℝ≥0 ↦ f (j,p.2)) ∘
    (fun z ↦ fun p : J × ℝ≥0 ↦ G.brownian p.1 (s+p.2) z-G.brownian p.1 s z)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

end
end MindFormal.ReflectedOU
