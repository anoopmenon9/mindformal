import MindFormal.Example.A617Settling.Values
import MindFormal.Tools.A617Settling.OriginalIntegral
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! ST8's innovation is the bounded predictable integral of the original
value Brownian source, on the original group filtration. -/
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
theorem original_value_loading (ε : ℝ)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (a : A) (b : Fin 2)
    (t : ℝ≥0) (ω : Ω) :
    ((A595Continuing.groupConstantNoise .settling ε a).noise G).driver.path t ω
      (.inr (.inr (.inl (0, b, ())))) =
        ε * G.brownian (a, .inr (.inr (.inl (0, b, ())))) t ω := by
  simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
    A595Continuing.groupConstantNoise, A595Continuing.groupMind, A595Continuing.mind,
    UnconfinedLearning.mind, Fintype.sum_prod_type]

theorem native_value_innovation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) (b : Fin 2) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      (native ε hε G complete s bits a ω).driver t (.inr (.inr (.inl (0, b, ())))) =
        ε * G.brownian (a, .inr (.inr (.inl (0, b, ())))) t ω := by
  filter_upwards [physicalBrownian_global_identification
    (experiment ε hε G complete s bits a).data.toPhysicalNoiseData] with ω hω t
  have he := congrArg (fun z ↦ z (.inr (.inr (.inl (0, b, ()))))) (hω.1 t)
  exact he.trans (original_value_loading ε G a b t ω)

theorem native_valueFactor_abs_le (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) (b : Fin 2) (t : ℝ≥0) (ω : Ω) :
    |valueFactor (valueEta b) (native ε hε G complete s bits a ω) t| ≤ 1 := by
  rw [abs_of_pos (show 0 < valueFactor (valueEta b)
    (native ε hε G complete s bits a ω) t from multiplier_pos _ _)]
  exact (valueFactor_bounds _ (valueEta_pos b).le _ _).2

def valueNoiseRow (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) (b : Fin 2) (T : ℝ≥0)
    (j : A × UnconfinedLearning.Coord) :
    Lp ℝ 2 (predMeasure G.filtration G.μ T) :=
  mulWeightOn T (fun t ω ↦ valueFactor (valueEta b)
    (native ε hε G complete s bits a ω) t)
    (native_valueFactor_predictable ε hε G complete s bits a _)
    (fun t _ ω ↦ native_valueFactor_abs_le ε hε G complete s bits a b t ω)
    (originalRow (μ := G.μ) (ℱ := G.filtration) T
      (a, .inr (.inr (.inl (0, b, ())))) ε j)

theorem native_transformed_noise_integral (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → Physical) (bits : A → Bool) (a : A) (b : Fin 2) (T : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ t ≤ T,
      transformedNoise (native ε hε G complete s bits a ω) b t =
        itoVecCont G.brownian T (valueNoiseRow ε hε G complete s bits a b T) t ω := by
  let := G.probability
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  let w := fun t ω ↦ valueFactor (valueEta b) (native ε hε G complete s bits a ω) t
  let v := fun t ω ↦ valueFactorRate (valueEta b) (native ε hε G complete s bits a ω) t
  have hp := original_weighted_parts hB T (a, .inr (.inr (.inl (0, b, ())))) ε w v
    (native_valueFactor_predictable ε hε G complete s bits a _)
    (fun t _ ω ↦ native_valueFactor_abs_le ε hε G complete s bits a b t ω)
    (ae_of_all _ fun ω ↦ (valueFactorRate_continuous _ _).continuousOn)
    (ae_of_all _ fun ω t ht ↦ valueFactor_derivative ε _ _ rfl ht.1)
  filter_upwards [hp, native_value_innovation ε hε G complete s bits a b,
    (G.isBrownian (a, .inr (.inr (.inl (0, b, ()))))).eval_zero_ae_eq_zero]
    with ω hp hi hz t ht
  unfold valueNoiseRow
  rw [hp t ht]
  unfold transformedNoise
  dsimp only [w, v]
  rw [Real.toNNReal_coe, hi, hz, sub_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [hi]
  ring

end
end MindFormal.A617Settling
