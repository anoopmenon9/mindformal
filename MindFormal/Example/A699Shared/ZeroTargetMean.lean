import MindFormal.Example.A699Shared.ZeroTargetConstruction
import MindFormal.Tools.A699Shared.OUExponentialRate
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.ZeroTargetWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem scalar_equation (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) :
    ∀ᵐ ω ∂G.μ, ∀ H : ℝ≥0, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ activity P G hG x v t ω) (activity_continuous P G hG x v ω))
      (restrictScalar H (fun t ↦ P.noise * zeroBrownian (G.isBrownian (.inr (.inl 0))) t ω)
        ((zeroBrownian_continuous (G.isBrownian (.inr (.inl 0))) ω).const_mul P.noise))
      (fun s ↦ P.rate * (0 - activity P G hG x v s.toNNReal ω)) := by
  filter_upwards [ae_driver P G hG x v] with ω hw H
  let D := (global P G hG x v ω).toFinite H
  have he := physical_scalar_dynamics D D.coupledHistory 0
  have hx : pathCoordinate (D.response D.coupledHistory) (.inr (.inl 0)) =
      restrictScalar H (fun t ↦ activity P G hG x v t ω) (activity_continuous P G hG x v ω) := by
    dsimp only [D, global]
    rw [← actualScalarPath_finite (data P G hG x v).toPhysicalNoiseData H 0 ω]
    ext t
    change mindActivity ((global P G hG x v ω).state t) 0 =
      mindActivity ((global P G hG x v ω).state t.val.toNNReal) 0
    rw [Real.coe_toNNReal _ t.property.1]
  have hd : pathCoordinate D.driver (.inr (.inl 0)) =
      restrictScalar H (fun t ↦ P.noise * zeroBrownian (G.isBrownian (.inr (.inl 0))) t ω)
        ((zeroBrownian_continuous (G.isBrownian (.inr (.inl 0))) ω).const_mul P.noise) := by
    ext t
    have ht : t.val.toNNReal = ⟨t, t.property.1⟩ := by
      apply NNReal.coe_injective
      exact Real.coe_toNNReal _ t.property.1
    change (global P G hG x v ω).driver ⟨t, t.property.1⟩ (.inr (.inl 0)) =
      P.noise * zeroBrownian (G.isBrownian (.inr (.inl 0))) t.val.toNNReal ω
    rw [ht]
    exact hw ⟨t, t.property.1⟩
  rw [hx, hd] at he
  apply he.congr_forcing
  intro s hs
  dsimp only
  have ht : D.scalarTarget D.coupledHistory 0 s = 0 := target_zero P _ _ _ 0
  rw [ht, ContinuousMap.coe_IccExtend,
    Set.IccExtend_of_mem H.coe_nonneg _ ⟨hs.1.le, hs.2.le⟩]
  rfl

/-- The source's global zero-target case is an actual full native run.
Its awareness mean is SI5 at zero target, so SI7's half-Gaussian prefactor
applies while all link/value innovations and native writers remain live. -/
theorem actual_mean (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x : ℝ≥0) (v : Fin 2 → ℝ) (α : ℝ) (hxα : (x : ℝ) ≤ α) :
    let τ : Ω → ℝ≥0∞ := levelHit (activity P G hG x v) α
    (∫⁻ ω, τ ω ∂G.μ) = ENNReal.ofReal (ouMeanPotential P.rate P.noise 0 α x) ∧
      (∀ᵐ ω ∂G.μ, τ ω < ∞) ∧ Integrable (fun ω ↦ (τ ω).toReal) G.μ ∧
      (∫ ω, (τ ω).toReal ∂G.μ) = ouMeanPotential P.rate P.noise 0 α x := by
  let := G.probability
  let W := zeroBrownian (G.isBrownian (.inr (.inl 0)))
  have h := ou_mean_barriers W (zeroBrownian_law _) (zeroBrownian_measurable _)
    (zeroBrownian_continuous _) ⟨P.rate, P.rate_pos.le⟩ P.noise 0 0 α x
    P.noise_pos.ne' x.coe_nonneg hxα (activity P G hG x v) (fun _ _ ↦ 0)
    (activity_continuous P G hG x v) (activity_measurable P G hG x v)
    (Filter.Eventually.of_forall (activity_zero P G hG x v))
    (scalar_equation P G hG x v) (Filter.Eventually.of_forall fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
  exact ⟨le_antisymm h.2.1 h.1, h.2.2.1, h.2.2.2.1,
    le_antisymm h.2.2.2.2.2 h.2.2.2.2.1⟩

end
end MindFormal.A699Shared.ZeroTargetWitness
