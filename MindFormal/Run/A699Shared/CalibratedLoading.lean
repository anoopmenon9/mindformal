import MindFormal.Run.A699Shared.BoundedLoading
import MindFormal.Run.A699Shared.NativeTarget
import MindFormal.Tools.A699Shared.CalibratedAmplitude
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The printed calibration on the actual physical paths, including all
preparation and test times. It constrains only the sought amplitude row;
other original sources, activities, writers, values and events remain in E.
This is primitive coefficient data, not a transformed equation or hit law. -/
def NativeCalibration (a : A) (i : Fin (N a)) (χ α : ℝ) (j₀ : J) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t j, (E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
      (.inr (.inl i)) j = if j = j₀ then
        calibratedAmplitude (E.observed.member a).activity.ν χ α
          (target E.observed a t ω i) (activity E.observed a t ω i) else 0

def nativeCalibratedBound (ν χ α : ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (χ ^ 2 + 4 * ν * α), Real.sqrt_nonneg _⟩

omit [Fintype J] in
theorem native_calibrated_loading_bound [Finite J] (a : A) (i : Fin (N a)) {χ α : ℝ} (j₀ : J)
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration E a i χ α j₀) :
    ∀ᵐ ω ∂μ, ∀ t j, |(E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j| ≤ nativeCalibratedBound (E.observed.member a).activity.ν χ α := by
  let := Fintype.ofFinite J
  filter_upwards [hc, E.observed.physical, nativeBoundedTarget_original E a] with ω hc hp hu t j
  rw [hc t j]
  split_ifs
  · rw [abs_of_nonneg (show 0 ≤ calibratedAmplitude _ _ _ _ _ from Real.sqrt_nonneg _)]
    have hb := calibrated_amplitude_bounds (T := target E.observed a t ω i) (U := 1)
      (E.observed.member a).activity.ν_pos.le hα hχ
      (by rw [← hu t i]; exact (nativeBoundedTarget_bounds E a t ω i).1)
      (by rw [← hu t i]; exact (nativeBoundedTarget_bounds E a t ω i).2) ((hp a t).1 i)
    convert hb.2.2 using 1 <;> simp [nativeCalibratedBound, activity]
    rfl
  · simpa only [abs_zero] using (nativeCalibratedBound
      (E.observed.member a).activity.ν χ α).coe_nonneg

omit [Fintype J] [DecidableEq J] in
theorem native_coordinate_time_integrable (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ writer E a ω s c) (Ioc 0 H)
      MathFin.ItoIntegralL2.timeMeasure := by
  filter_upwards [finite_horizon_dynamics E] with ω hh
  obtain ⟨k, hk, hw⟩ := hh H
  let L : MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ := ContinuousLinearMap.proj c
  exact L.integrable_comp (hw a).1

end
end MindFormal.A699Shared
