import MindFormal.Run.ConstantScalarPassage
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]

/-- 02.20 / SE1, B5--B6 primitive single-source loading. For constant-noise
run data, a coordinate i and a matrix row equal to sigma at source j and
zero elsewhere, the actual centered innovation is AE exactly sigma times
that original Brownian source on every horizon. Sigma may have either sign
here. No independent source, solved-path equality or Brownian row law is
assumed; the common zero-start extension and the finite row sum prove it. -/
theorem actualScalarDriver_single_source (S : PhysicalBrownianData Ω N n T Λ J)
    (H : ℝ≥0) (i : Fin N) (j : J) (σ : ℝ)
    (hrow : ∀ k, S.noise.matrix (.inr (.inl i)) k = if k = j then σ else 0) :
    ∀ᵐ z ∂S.μ, ∀ t : HorizonTime (H : ℝ),
      actualScalarDriver S H i z t-actualScalarDriver S H i z ⟨0,le_rfl,H.coe_nonneg⟩ =
        σ*S.noise.brownian j ⟨t,t.property.1⟩ z := by
  classical
  filter_upwards [physicalBrownian_good_ae S,(S.noise.isBrownian j).eval_zero_ae_eq_zero]
    with z hz hzero
  intro t
  have hd (u : HorizonTime (H : ℝ)) : actualScalarDriver S H i z u =
      constantLoading S.noise.matrix S.noise.brownian ⟨u,u.property.1⟩ z (.inr (.inl i)) := by
    dsimp [actualScalarDriver,pathCoordinate,PhysicalGlobalData.toFinite,
      PhysicalNoiseData.globalData]
    simp only [dite_eq_left hz]
    rfl
  rw [hd,hd]
  suffices hh : σ = 0 ∨ S.noise.brownian j (⟨0,le_rfl⟩ : ℝ≥0) z = 0 by
    simpa [constantLoading,hrow] using hh
  exact Or.inr hzero

end
end MindFormal
