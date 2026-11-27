import MindFormal.Example.A617Settling.ValueNoise
import MindFormal.Tools.A617Settling.RowBounds
import MindFormal.Tools.A617Settling.NoiseAllowance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Uniform L2 allowances for the actual original relation innovation
and the transformed value innovations, for every finite population. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open ItoFiltration
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    IsProbabilityMeasure G.μ := G.probability

omit [Nonempty A] in
theorem original_relation_loading (ε : ℝ)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (a : A)
    (t : ℝ≥0) (ω : Ω) :
    ((A595Continuing.groupConstantNoise .settling ε a).noise G).driver.path t ω
      (.inl (0, 0)) = ε * G.brownian (a, .inl (0, 0)) t ω := by
  simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
    A595Continuing.groupConstantNoise, A595Continuing.groupMind, A595Continuing.mind,
    UnconfinedLearning.mind, Fintype.sum_prod_type]

theorem native_relation_innovation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      (native ε hε G complete s bits a ω).driver t (.inl (0, 0)) =
        ε * G.brownian (a, .inl (0, 0)) t ω := by
  filter_upwards [physicalBrownian_global_identification
    (experiment ε hε G complete s bits a).data.toPhysicalNoiseData] with ω hω t
  have he := congrArg (fun z ↦ z (.inl (0, 0))) (hω.1 t)
  exact he.trans (original_relation_loading ε G a t ω)

omit [Nonempty A] in
def rawNoiseMaximum (ε : ℝ) (G : EquationGround Ω (A × UnconfinedLearning.Coord))
    (j : A × UnconfinedLearning.Coord) (s : ℝ≥0) : Ω → ℝ :=
  originalBlockMaximum (B := G.brownian) s
    (originalRow (μ := G.μ) (ℱ := G.filtration) (s + 4) j ε)

omit [Nonempty A] in
theorem raw_noise_maximum (ε : ℝ) (G : EquationGround Ω (A × UnconfinedLearning.Coord))
    (j : A × UnconfinedLearning.Coord) (s : ℝ≥0) :
    MemLp (rawNoiseMaximum ε G j s) 2 G.μ ∧
    lpNorm (rawNoiseMaximum ε G j s) 2 G.μ ≤ 4 * |ε| ∧
    ∀ᵐ ω ∂G.μ, ∀ t ≤ (4 : ℝ≥0),
      |ε * (G.brownian j (s + t) ω - G.brownian j s ω)| ≤ rawNoiseMaximum ε G j s ω := by
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have hm := original_four_unit_maximum hB s _
    (originalRow_bound (μ := G.μ) (ℱ := G.filtration) (s + 4) j ε)
  refine ⟨hm.1, hm.2.1, ?_⟩
  filter_upwards [hm.2.2, original_integral_all hB (s + 4) j ε] with ω hm hi t ht
  have h := hm t ht
  rw [hi (s + t) (by simpa only [add_comm] using add_le_add_left ht s), hi s (by simp)] at h
  have he : ε * (G.brownian j (s + t) ω - G.brownian j 0 ω) -
      ε * (G.brownian j s ω - G.brownian j 0 ω) =
      ε * (G.brownian j (s + t) ω - G.brownian j s ω) := by ring
  rw [he] at h
  exact h

def valueNoiseMaximum (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) (b : Fin 2) (t : ℝ≥0) : Ω → ℝ :=
  originalBlockMaximum (B := G.brownian) t
    (valueNoiseRow ε hε G complete s bits a b (t + 4))

theorem value_noise_maximum (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) (b : Fin 2) (t : ℝ≥0) :
    MemLp (valueNoiseMaximum ε hε G complete s bits a b t) 2 G.μ ∧
    lpNorm (valueNoiseMaximum ε hε G complete s bits a b t) 2 G.μ ≤ 4 * ε ∧
    ∀ᵐ ω ∂G.μ, ∀ u ≤ (4 : ℝ≥0),
      |transformedNoise (native ε hε G complete s bits a ω) b (t + u) -
        transformedNoise (native ε hε G complete s bits a ω) b t| ≤
        valueNoiseMaximum ε hε G complete s bits a b t ω := by
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have hb := weighted_originalRow_bound (μ := G.μ) (ℱ := G.filtration) (t + 4)
    ((a, .inr (.inr (.inl (0, b, ())))) : A × UnconfinedLearning.Coord) ε _
    (native_valueFactor_predictable ε hε G complete s bits a _)
    (fun u _ ω ↦ native_valueFactor_abs_le ε hε G complete s bits a b u ω)
  have hm := original_four_unit_maximum hB t
    (valueNoiseRow ε hε G complete s bits a b (t + 4)) hb
  refine ⟨hm.1, ?_, ?_⟩
  · simpa only [valueNoiseMaximum, abs_of_pos hε] using hm.2.1
  · filter_upwards [hm.2.2,
      native_transformed_noise_integral ε hε G complete s bits a b (t + 4)]
      with ω hm hi u hu
    have hit := hi (t + u) (by simpa only [add_comm] using add_le_add_left hu t)
    simp only [NNReal.coe_add] at hit
    rw [hit, hi t (by simp)]
    exact hm u hu

end
end MindFormal.A617Settling
