import MindFormal.Example.A630NativeMargins.Signs
import MindFormal.Example.A630NativeMargins.HeldComparison
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- In each of the two complete source families, directly evaluating the
held full pool gives target one quarter and its entire held activity
comparison stays one quarter. The relation, trace, value, input and focus
are exactly the declared initial data. This is calculated from the native
equations, rather than supplied as a reference-target premise. -/
@[clause "02.20" 8]
theorem result_02_20_8_held_L636 (γ ε : ℝ) (negative : Bool) :
    normalizedTarget (mind γ ε).activity.σ (mind γ ε).activity.g
      (assembledInputs (mind γ ε).drift (fun _ ↦ input negative) 0
        (start negative).val) 0 = 1 / 4 ∧
    ∀ t : ℝ, expConv 1 (1 / 4) (fun _ ↦ 1 / 4) t = 1 / 4 :=
  ⟨held_target γ ε negative,held_activity⟩

/-- RP4's two complete one-content families retain both native writers,
the full positive pool, the ordinary activity floor, and three independent
positive original loadings. For every sufficiently short fixed positive
time their expected gaps from the held comparison 1/4 have opposite signs
for all sufficiently small positive loadings. No sign or UI is a premise. -/
@[clause "02.20" 8]
theorem result_02_20_8_learning_L636 {γ : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    (∀ (ε : ℝ) (hε : 0 < ε) (negative : Bool),
      (data hγ hε G hG negative).toPhysicalBrownianData.EvaluatedCompleteRun) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioc 0 δ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (1/4 < ∫ ω, scaledActivity hγ G hG false t ε ω ∂G.μ) ∧
        (∫ ω, scaledActivity hγ G hG true t ε ω ∂G.μ) < 1/4 := by
  refine ⟨fun ε hε negative ↦ complete_run hγ hε G hG negative, ?_⟩
  obtain ⟨δp,hp,hpos⟩ := exists_strict_learning_means hγ G hG false
  obtain ⟨δn,hn,hneg⟩ := exists_strict_learning_means hγ G hG true
  refine ⟨min δp δn,lt_min hp hn,fun t ht ↦ ?_⟩
  exact (hpos t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩).and
    (hneg t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩)

/-- The Taylor coefficients are computed from the complete native ODE.
The finite third-derivative bound and every uniform moment/UI hypothesis
needed for the small-noise means are derived on a positive interval. -/
@[clause "02.20" 8]
theorem result_02_20_8_taylor_moments_L636 {γ : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) :
    taylorCoefficient γ false = γ/256 ∧ taylorCoefficient γ true = -γ/512 ∧
    ∃ H : ℝ≥0, 0 < H ∧ 0 ≤ thirdDerivativeBound hγ negative H ∧
      (∀ t ∈ Icc 0 (H : ℝ),
        ‖iteratedDerivWithin 3 (referenceActivity hγ negative) (Icc 0 H) t‖ ≤
          thirdDerivativeBound hγ negative H) ∧
      (∀ t ∈ Icc 0 (H : ℝ),
        |referenceActivity hγ negative t - 1/4 - taylorCoefficient γ negative*t^2| ≤
          thirdDerivativeBound hγ negative H*t^3/6) ∧
      MemLp (uniformEnvelope G H) 2 G.μ ∧
      (∀ᵐ ω ∂G.μ, ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        ∀ t : HorizonTime (H : ℝ),
        |mindActivity ((global hγ hε G hG negative ω).state t) 0| ≤ uniformEnvelope G H ω) ∧
      ∀ t : HorizonTime (H : ℝ),
        UniformIntegrable (fun ε : Ioc (0 : ℝ) 1 ↦
          scaledActivity hγ G hG negative t ε) 2 G.μ ∧
        Tendsto (fun ε ↦ ∫ ω, scaledActivity hγ G hG negative t ε ω ∂G.μ)
          (𝓝[>] (0 : ℝ)) (𝓝 (referenceActivity hγ negative t)) := by
  obtain ⟨H,hH,branch⟩ := exists_learning_interval hγ negative
  obtain ⟨hK,hder,hTaylor⟩ := reference_taylor hγ negative hH branch
  exact ⟨rfl,rfl,H,hH,hK,hder,hTaylor,uniform_envelope_memLp G H,
    uniform_activity_moments hγ G hG negative H,fun t ↦
      ⟨learning_uniformIntegrable hγ G hG negative H t,
        learning_mean_tendsto hγ G hG negative H branch t⟩⟩

end
end MindFormal.A630NativeMargins.Learning
