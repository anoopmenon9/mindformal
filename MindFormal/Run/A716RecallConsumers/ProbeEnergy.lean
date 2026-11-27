/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.ProbeChart

/-! The actual stopped chart row, its original-source difference energy and its bill. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open A699Shared ItoFiltration
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

namespace ProbeData
variable (C : ProbeData E a H)

def EnergyBand (i : Fin (N a)) (χ α : ℝ) : Prop :=
  let ν := (E.observed.member a).activity.ν
  ∃ D : CalibratedWindow hB H ν χ α,
    D.X = cappedActivity (fun t ω ↦ activity E.observed a t ω i) α H ∧
    D.U = (fun t ω ↦ nativeBoundedTarget E a t ω i) ∧
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ C.εenv ∧
    ∃ rY : OriginalRow ℱ μ H J,
      (∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H), rY j (s, ω) =
        if s ≤ D.τ ω then if j = D.j₀ then
          calibratedAmplitude ν χ α (D.U s ω) (D.X s ω) /
            calibratedAmplitude ν χ α (C.refTarget i) (D.X s ω) else 0 else 0) ∧
      (∀ᵐ ω ∂μ, ∀ s ≤ H,
        calibratedTransform ν χ (C.refTarget i) (D.X s ω) -
          calibratedTransform ν χ (C.refTarget i) (D.X 0 ω) =
          (∫ t in Ioc 0 s, if t ≤ D.τ ω then
            calibratedResidual ν χ α (C.refTarget i) (D.U t ω) (D.X t ω) else 0 ∂timeMeasure) +
          (D.K s ω - D.K 0 ω) / χ + rowCont hB H rY s ω) ∧
      let e := rY - stoppedCoordinateRow (μ := μ) H D.j₀ D.stopping
      (∀ᵐ ω ∂μ, ω ∈ G → ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
        ∑ j, (e j (t, ω)) ^ 2 ≤ (calibratedLoadingConstant ν χ α * C.δT) ^ 2) ∧
      (∀ᵐ ω ∂μ, ω ∈ G → sqIntegral H (fun z j ↦ e j z) ω ≤
        ENNReal.ofReal ((calibratedLoadingConstant ν χ α * C.δT) ^ 2 * H)) ∧
      (C.δT = 0 → ∀ᵐ ω ∂μ, ω ∈ G → ∀ t ≤ H, rowCont hB H e t ω = 0) ∧
      ∀ b : ℝ, 0 ≤ b → (0 < C.δT → 0 < b) →
        ∃ Fγ : Set Ω, μ.real Fγ ≤ calibratedFailureAllowance ν χ α C.δT H b ∧
          ∀ᵐ ω ∂μ, ω ∈ G → ω ∉ Fγ → ∀ t ≤ H, |rowCont hB H e t ω| ≤ b

theorem energy_event (i : Fin (N a)) (j₀ : J) {χ α : ℝ}
    (hα : 0 < α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration E a i χ α j₀) (hH : 0 < H)
    (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0) : C.EnergyBand i χ α := by
  let ν := (E.observed.member a).activity.ν
  have hν : 0 < ν := (E.observed.member a).activity.ν_pos
  obtain ⟨D, hX, hU⟩ := native_calibrated_window E a i j₀ hα.le hχ hc H
    (by rw [C.lower]; rfl) (C.upper _)
  obtain ⟨G, hm, hmass, hg⟩ := C.target_event hψ
  obtain ⟨rY, hcoeff, hito⟩ := calibrated_chart_ito hB H D.r D.j₀ D.τ D.c D.A D.X D.U D.K
    hν hα.le hχ (C.refTarget_nonneg i) D.equation D.c_measurable D.A_measurable
    D.predictable D.continuous D.drift_integrable D.finite_part
    (D.K_continuous.mono fun _ h ↦ h.continuousOn) D.K_monotone D.K_floor D.range
    D.target_nonnegative D.coefficients
  have hData : ∀ᵐ ω ∂μ, ω ∈ G → ∀ t ≤ H,
      D.X t ω ∈ Icc 0 α ∧ 0 ≤ D.U t ω ∧ |D.U t ω - C.refTarget i| ≤ C.δT := by
    filter_upwards [D.range, D.target_nonnegative, hg, nativeBoundedTarget_original E a]
      with ω hx hu hg hbounded hω t ht
    refine ⟨hx t ht, hu t ht, ?_⟩
    rw [hU]
    change |nativeBoundedTarget E a t ω i - C.refTarget i| ≤ C.δT
    rw [hbounded t i]
    exact (hg hω i).2 t ht
  have hEnergy := calibrated_loading_difference_energy rY D.j₀ D.stopping D.U D.X G
    hν.le hα.le hχ (C.refTarget_nonneg i) hcoeff hData
  let e := rY - stoppedCoordinateRow (μ := μ) H D.j₀ D.stopping
  refine ⟨D, hX, hU, G, hm, hmass, rY, hcoeff, hito, hEnergy, ?_, ?_, ?_⟩
  · filter_upwards [hEnergy] with ω he hω
    exact sqIntegral_le_of_path (fun z j ↦ e j z) ω (he hω)
  · intro hz
    apply original_zero_on_event hB e G
    simpa only [hz, mul_zero, zero_pow (by decide : 2 ≠ 0)] using hEnergy
  · intro b hb hbp
    have hσ : 0 < calibratedLoadingConstant ν χ α := by
      have hmarg : 0 < calibratedMarginRoot ν χ α :=
        Real.sqrt_pos.2 (calibrated_margin hν.le hα.le hχ).2
      unfold calibratedLoadingConstant
      positivity
    obtain ⟨Fγ, hp, he⟩ := original_excursion_budget hB hH e G
      (mul_nonneg hσ.le C.δT_nonneg) hb
      (fun h ↦ hbp ((mul_pos_iff_of_pos_left hσ).mp h)) hEnergy
    have hzero : calibratedLoadingConstant ν χ α * C.δT = 0 ↔ C.δT = 0 := by
      exact mul_eq_zero.trans (or_iff_right hσ.ne')
    refine ⟨Fγ, ?_, he⟩
    simpa only [hzero, calibratedFailureAllowance, calibratedLoadingFailure] using hp

end ProbeData
end
end MindFormal.A716RecallConsumers
