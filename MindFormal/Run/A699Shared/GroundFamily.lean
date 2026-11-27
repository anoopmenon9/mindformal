import MindFormal.Run.Ground
import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- An injective selection of the original source basis retains the full
relative-filtration Brownian law and joint independence. The past sigma
field is unchanged. -/
theorem groundSubfamily {Ω J I : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω J) (j : I ↪ J) :
    BrownianFiltration G.μ G.filtration (fun i ↦ G.brownian (j i)) := by
  refine ⟨fun i ↦ G.isBrownian (j i), fun i ↦ G.adapted (j i),
    G.joint_independent.precomp j.injective, fun s ↦ ?_⟩
  apply indep_of_indep_of_le_right (G.future_independent s)
  have hm : Measurable (fun f : J × ℝ≥0 → ℝ ↦ fun p : I × ℝ≥0 ↦ f (j p.1,p.2)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  change MeasurableSpace.comap ((fun f : J × ℝ≥0 → ℝ ↦
    fun p : I × ℝ≥0 ↦ f (j p.1,p.2)) ∘
    (fun z ↦ fun p : J × ℝ≥0 ↦ G.brownian p.1 (s+p.2) z-G.brownian p.1 s z)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

end
end MindFormal.A699Shared
