import MindFormal.Example.A617Settling.ResidualMoments
set_option linter.style.header false

/-! ST11 in the original physical coordinates, for every residual preparation. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The same finite constant bounds the second moment of every physical
coordinate of every member, at every nonnegative elapsed time. -/
theorem native_population_second_moments (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : A) (j : UnconfinedLearning.Coord) (t : ℝ≥0),
      MemLp (fun ω ↦ (native ε hε G complete s a ω).state t j) 2 G.μ ∧
      (∫ ω, (native ε hε G complete s a ω).state t j ^ 2 ∂G.μ) ≤ C := by
  obtain ⟨C, hC⟩ := native_population_uniform_l2 ε hε G complete s
  refine ⟨|C| ^ 2, sq_nonneg _, fun a j t ↦ ⟨(hC a j t).1, ?_⟩⟩
  rw [← lpNorm_two_sq (hC a j t).1]
  simpa only [pow_two] using
    mul_self_le_mul_self lpNorm_nonneg ((hC a j t).2.trans (le_abs_self _))

end
end MindFormal.A617Settling.Residual
