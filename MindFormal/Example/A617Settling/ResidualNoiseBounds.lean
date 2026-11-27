import MindFormal.Example.A617Settling.ResidualValueNoise
import MindFormal.Example.A617Settling.NoiseBounds
import MindFormal.Tools.A617Settling.RowBounds
import MindFormal.Tools.A617Settling.NoiseAllowance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Uniform L2 allowances for the actual original relation innovation
and the transformed value innovations, for every finite population. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open ItoFiltration
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    IsProbabilityMeasure G.μ := G.probability

def valueNoiseMaximum (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) (t : ℝ≥0) : Ω → ℝ :=
  originalBlockMaximum (B := G.brownian) t
    (valueNoiseRow ε hε G complete s a b (t + 4))

theorem value_noise_maximum (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) (t : ℝ≥0) :
    MemLp (valueNoiseMaximum ε hε G complete s a b t) 2 G.μ ∧
    lpNorm (valueNoiseMaximum ε hε G complete s a b t) 2 G.μ ≤ 4 * ε ∧
    ∀ᵐ ω ∂G.μ, ∀ u ≤ (4 : ℝ≥0),
      |transformedNoise (native ε hε G complete s a ω) b (t + u) -
        transformedNoise (native ε hε G complete s a ω) b t| ≤
        valueNoiseMaximum ε hε G complete s a b t ω := by
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have hb := weighted_originalRow_bound (μ := G.μ) (ℱ := G.filtration) (t + 4)
    ((a, .inr (.inr (.inl (0, b, ())))) : A × UnconfinedLearning.Coord) ε _
    (native_valueFactor_predictable ε hε G complete s a _)
    (fun u _ ω ↦ native_valueFactor_abs_le ε hε G complete s a b u ω)
  have hm := original_four_unit_maximum hB t
    (valueNoiseRow ε hε G complete s a b (t + 4)) hb
  refine ⟨hm.1, ?_, ?_⟩
  · simpa only [valueNoiseMaximum, abs_of_pos hε] using hm.2.1
  · filter_upwards [hm.2.2,
      native_transformed_noise_integral ε hε G complete s a b (t + 4)]
      with ω hm hi u hu
    have hit := hi (t + u) (by simpa only [add_comm] using add_le_add_left hu t)
    simp only [NNReal.coe_add] at hit
    rw [hit, hi t (by simp)]
    exact hm u hu

end
end MindFormal.A617Settling.Residual
