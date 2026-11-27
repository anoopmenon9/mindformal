import MindFormal.Run.A617Settling.EvolutionActivity
import MindFormal.Tools.A617Settling.FreeForecast
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Identifying coordinates after analytic drift removal. The identities
consume the full physical equation and preserve its zero-floor reflection. -/
namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem activity_free_path (R : Evolution N n T Λ) (H : ℝ≥0)
    (i : Fin N) (ε : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ))
    (hw : ∀ t : Icc (0 : ℝ≥0) H,
      (∫ s in (0 : ℝ)..(t : ℝ),
        assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inr (.inl i))) +
        R.driver t (.inr (.inl i)) = ε * w t) :
    pathCoordinate (R.finitePath H) (.inr (.inl i)) =
      freeActivityPath H (mindActivity R.start.val i) ε w := by
  let j : CoordinateIndex (Fin N) n T Λ := .inr (.inl i)
  let f := fun t ↦ assembledDrift R.data (R.input t) (R.pulse t) (R.state t)
  let F := pathCoordinate (forcingInput H.coe_nonneg f
    (R.drift_integrable le_rfl H.coe_nonneg) R.start.val (R.finiteDriver H)) j
  have hx : floorReflection F = pathCoordinate (R.finitePath H) j := by
    ext t
    exact congrArg (fun p : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) ↦ p t j)
      (R.reflected_eq H)
  have hF : F = freeActivityInput H (mindActivity R.start.val i) ε w := by
    ext t
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hc := proj.intervalIntegral_comp_comm (R.drift_integrable le_rfl t.property.1)
    change (∫ s in (0 : ℝ)..(t : ℝ), f s j) =
      (∫ s in (0 : ℝ)..(t : ℝ), f s) j at hc
    change R.start.val j + (∫ s in (0 : ℝ)..(t : ℝ), f s) j +
      R.driver ⟨t, t.property.1⟩ j = R.start.val j + ε * w (realHorizonNN H t)
    rw [← hc, add_assoc]
    apply congrArg (fun z ↦ R.start.val j + z)
    convert hw (realHorizonNN H t) using 1
    rfl
  exact hx.symm.trans (congrArg floorReflection hF)

theorem activity_free_endpoint (R : Evolution N n T Λ) (H : ℝ≥0)
    (i : Fin N) (ε : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ))
    (hw : ∀ t : Icc (0 : ℝ≥0) H,
      (∫ s in (0 : ℝ)..(t : ℝ),
        assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inr (.inl i))) +
        R.driver t (.inr (.inl i)) = ε * w t) :
    mindActivity (R.state H) i =
      freeActivityEndpoint H (mindActivity R.start.val i) ε w := by
  have he := congrArg (fun p : C(HorizonTime (H : ℝ), ℝ) ↦
    p ⟨H, H.coe_nonneg, le_rfl⟩) (R.activity_free_path H i ε w hw)
  exact (congrArg (fun z ↦ mindActivity z i)
    (R.state_at H ⟨H, H.coe_nonneg, le_rfl⟩)).trans he

end
end MindFormal.A617Settling.Evolution
