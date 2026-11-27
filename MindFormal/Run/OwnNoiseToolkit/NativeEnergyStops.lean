import MindFormal.Run.OwnNoiseToolkit.NativeEnergy
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration

namespace OwnNoiseToolkit
variable {Ω J : Type*} [Fintype J]

/-- Cutting at a pathwise time computes the original accumulated energy at
that time, including its endpoint. No stopping or measurability premise is
needed for this fixed-path equality. -/
theorem sqIntegral_cut (T : ℝ≥0) (F : ℝ≥0 × Ω → J → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    sqIntegral T (fun z j ↦ if (z.1 : WithTop ℝ≥0) ≤ τ z.2 then F z j else 0) ω =
      sqIntegral (stopTime (τ ω) T) F ω := by
  let r := stopTime (τ ω) T
  have hr : r ≤ T := stopTime_le _ _
  have he (s : ℝ≥0) (hs : s ≤ T) : (s : WithTop ℝ≥0) ≤ τ ω ↔ s ≤ r := by
    constructor
    · intro h
      have hsr : (s : WithTop ℝ≥0) ≤ (stopTime (τ ω) T : WithTop ℝ≥0) := by
        rw [coe_stopTime]
        exact le_min (WithTop.coe_le_coe.mpr hs) h
      exact WithTop.coe_le_coe.mp hsr
    · intro h
      have hsr : (s : WithTop ℝ≥0) ≤ (stopTime (τ ω) T : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.mpr h
      rw [coe_stopTime] at hsr
      exact hsr.trans (min_le_right _ _)
  have hmask : (fun s : ℝ≥0 ↦ ∑ j, ‖if (s : WithTop ℝ≥0) ≤ τ ω then F (s, ω) j else 0‖ₑ ^ 2)
      =ᵐ[MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 T)]
      (Iic r).indicator (fun s ↦ ∑ j, ‖F (s, ω) j‖ₑ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases h : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [indicator_of_mem (show s ∈ Iic r from (he s hs.2).mp h)]
      simp only [ite_eq_left h]
    · simp only [ite_eq_right h, enorm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
        indicator_of_notMem (show s ∉ Iic r from mt (he s hs.2).mpr h)]
  change (∫⁻ s, _ ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 T)) = _
  rw [lintegral_congr_ae hmask, lintegral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hs : Iic r ∩ Ioc 0 T = Ioc 0 r := by
    ext s
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hr⟩⟩
  rw [hs]
  rfl

end OwnNoiseToolkit
namespace StateExperiment
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

theorem nativeStoppedEnergy_controller (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, E.nativeStoppedEnergy a τ E.horizon ω =
      ENNReal.ofReal (E.nativeEnergy a (stopTime (τ ω) E.horizon) ω) := by
  filter_upwards [E.nativeEnergy_original a] with ω hω
  rw [nativeStoppedEnergy, OwnNoiseToolkit.sqIntegral_cut]
  exact (hω _ (stopTime_le _ _)).symm

/-- The native closed energy exit discharges the L² obligation. This is
derived stopped energy, not an expectation premise on the original row. -/
theorem nativeEnergyExit_energy_le (a : CoordinateIndex (Fin N) n T Λ → ℝ) (Q : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, E.nativeStoppedEnergy a (E.nativeEnergyExit a Q) E.horizon ω ≤ Q := by
  filter_upwards [E.nativeStoppedEnergy_controller a (E.nativeEnergyExit a Q)] with ω hω
  rw [hω, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  apply E.nativeEnergy_le_before_exit a Q ω
  rw [coe_stopTime]
  exact min_le_right _ _

theorem nativeEnergyExit_expected_energy (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (Q : ℝ≥0) :
    (∫⁻ ω, E.nativeStoppedEnergy a (E.nativeEnergyExit a Q) E.horizon ω ∂E.ground.μ) < ⊤ := by
  have := E.ground.probability
  apply lt_of_le_of_lt (lintegral_mono_ae (E.nativeEnergyExit_energy_le a Q))
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.coe_lt_top

/-- Explicit native application with every stopped L² field constructed. -/
theorem linearNoise_energyExit_integral (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (Q : ℝ≥0) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t,
      stoppedProcess (E.linearNoise a) (E.nativeEnergyExit a Q) t ω =
        itoVecCont E.ground.brownian E.horizon
          (E.stoppedNativeRow a (E.nativeEnergyExit_stopping a Q)
            (E.nativeEnergyExit_expected_energy a Q)) t ω :=
  E.linearNoise_stopped_eq_nativeIntegral a (E.nativeEnergyExit_stopping a Q)
    (E.nativeEnergyExit_expected_energy a Q)

end StateExperiment
end
end MindFormal
