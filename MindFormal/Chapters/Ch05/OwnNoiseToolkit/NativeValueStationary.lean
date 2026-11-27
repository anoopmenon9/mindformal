import MindFormal.Chapters.Ch05.RetellingStationary
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueIdentity
set_option linter.style.header false

/-! F1.8 is a necessary balance conditional on stationarity and finite
integrability. It asserts neither existence nor convergence to stationarity. -/
namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Necessary conditional stationary balance. Joint finite - interval drift
integrability is the explicit Fubini form of the source's integrability
hypothesis. Stationarity is used only through the two equal expectations.
The original innovation's zero mean is derived above, never postulated. -/
theorem stationary_value_balance (E : StateExperiment Ω N n T Λ J)
    (i : Fin N) (m : Fin n) (a : T) (t : ℝ≥0) (ht : 0 < t)
    (hL2 : ∀ k, MemLp (Retelling.nativeLoading E (.inr (.inr (.inl (i, m, a)))) k) 2
      (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (hstate0 : Integrable (fun ω ↦ ownValue E ω i m a 0) E.ground.μ)
    (hstatet : Integrable (fun ω ↦ ownValue E ω i m a t) E.ground.μ)
    (hstate : (∫ ω, ownValue E ω i m a t ∂E.ground.μ) =
      ∫ ω, ownValue E ω i m a 0 ∂E.ground.μ)
    (hdrift : Integrable (fun z : ℝ × Ω ↦
      assembledDrift (E.supportHistory z.2).data ((E.supportHistory z.2).input z.1)
        ((E.supportHistory z.2).pulse z.1) ((E.supportHistory z.2).state z.1) (.inr (.inr
          (.inl (i, m, a)))))
      ((volume.restrict (uIoc 0 (t : ℝ))).prod E.ground.μ))
    (hstationary : ∀ s ∈ Icc 0 (t : ℝ),
      (∫ ω, assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inr (.inr (.inl (i,
          m, a)))) ∂E.ground.μ) =
      ∫ ω, assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inr (.inr (.inl (i,
          m, a)))) ∂E.ground.μ) :
    (∫ ω, (E.supportHistory ω).p 0 i * E.mind.η m * responseAt (E.supportHistory ω) a 0 m
      ∂E.ground.μ) = 0 := by
  have := E.ground.probability
  let F := fun s ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
    ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inr (.inr (.inl (i, m, a))))
  have hi : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), F s ω) E.ground.μ := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (by simpa only [uIoc_of_le t.coe_nonneg] using hdrift.integral_prod_right)
  have hnoise := Retelling.native_noise_mean E (.inr (.inr (.inl (i, m, a)))) hL2 t
  have he : (fun ω ↦ ownValue E ω i m a t - ownValue E ω i m a 0) =ᵐ[E.ground.μ]
      fun ω ↦ (∫ s in (0 : ℝ)..(t : ℝ), F s ω) + E.ownPath t ω (.inr (.inr (.inl (i, m, a)))) := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
      E.ownDriver.zero] with ω hω hzero
    have h := physicalGlobal_increment (E.supportHistory ω) (.inr (.inr (.inl (i, m, a)))) rfl
      (t0 := 0) (t := (t : ℝ)) le_rfl t.coe_nonneg
    have hz : E.ownPath 0 ω (.inr (.inr (.inl (i, m, a)))) = 0 := congrFun hzero (.inr
      (.inr (.inl (i, m, a))))
    simpa only [ownValue, mindValue, E.own_driver_eq hω, hz,
      Real.toNNReal_coe, Real.toNNReal_zero, E.ownDriver.zero, Pi.zero_apply, sub_zero, F] using h
  have hexp := integral_congr_ae he
  rw [integral_sub hstatet hstate0, integral_add hi hnoise.1, hnoise.2, hstate, sub_self,
    add_zero] at hexp
  have hfub := intervalIntegral_integral_swap (a := 0) (b := (t : ℝ)) (f := F) hdrift
  change (∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, F s ω ∂E.ground.μ) =
    ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), F s ω) ∂E.ground.μ at hfub
  have hc : (∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, F s ω ∂E.ground.μ) =
      (t : ℝ) * (∫ ω, F 0 ω ∂E.ground.μ) := by
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), (∫ ω, F 0 ω ∂E.ground.μ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        exact hstationary s (by simpa only [uIcc_of_le t.coe_nonneg] using hs)
      _ = _ := by simp
  have hz : (∫ ω, F 0 ω ∂E.ground.μ) = 0 := by
    have heq : (t : ℝ) * (∫ ω, F 0 ω ∂E.ground.μ) = 0 := hc.symm.trans (hfub.trans hexp.symm)
    exact (mul_eq_zero.mp heq).resolve_left (ne_of_gt (show 0 < (t : ℝ) from ht))
  convert hz using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ by
    dsimp only [F]
    rw [value_drift]
    change (E.supportHistory ω).p 0 i * E.mind.η m * _ =
      E.mind.η m * ((E.supportHistory ω).p 0 i * _)
    ring

end
end MindFormal.ValueRetention
