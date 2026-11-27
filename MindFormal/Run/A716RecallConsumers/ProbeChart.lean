/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.ProbeNominal

/-! The full native enclosure supplies the fixed-chart event and original
loading-error energy, without conditioning the Brownian source. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared ItoFiltration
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

omit [Fintype J] [DecidableEq J] in
theorem target_event [Finite J] (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ C.εenv ∧
      ∀ᵐ ω ∂μ, ω ∈ G → ∀ i,
        |activity E.observed a 0 ω i - C.xstar i| ≤ C.δ₀ ∧
        ∀ t ≤ H, |target E.observed a t ω i - C.refTarget i| ≤ C.δT := by
  obtain ⟨G, hm, hmass, hinit, hg⟩ := C.input_event
  refine ⟨G, hm, hmass, ?_⟩
  filter_upwards [hg] with ω hg hω i
  refine ⟨hinit ω hω i, ?_⟩
  intro t ht
  have he : support E.observed a t ω = fun j ↦ max (completeRawInput E a t ω j) 0 := by
    funext j
    exact hψ _
  unfold target
  rw [he]
  exact rectified_target_error (E.observed.member a).activity.σ_pos
    (E.observed.member a).activity.g_pos (E.observed.member a).activity.g_lt_one
    _ C.Istar C.δI ((hg hω t ht).2.2.2) i

def ChartBand (i : Fin (N a)) (χ α b : ℝ) : Prop :=
  ∃ D : CalibratedWindow hB H (E.observed.member a).activity.ν χ α,
    D.X = cappedActivity (fun t ω ↦ activity E.observed a t ω i) α H ∧
    D.U = (fun t ω ↦ nativeBoundedTarget E a t ω i) ∧
    ∃ F : Set Ω, μ.real F ≤ min 1 (C.εenv + calibratedFailureAllowance
      (E.observed.member a).activity.ν χ α C.δT H b) ∧
    ∀ᵐ ω ∂μ, ω ∉ F → ∀ t ≤ D.τ ω,
      |calibratedTransform (E.observed.member a).activity.ν χ (C.refTarget i) (D.X t ω) -
        reflectedBrownianPath (calibratedTransform (E.observed.member a).activity.ν χ
          (C.refTarget i) (min (C.xstar i) α))
          (fun s ↦ zeroBrownian (hB.brownian D.j₀) s ω)
          (zeroBrownian_continuous (hB.brownian D.j₀) ω) t| ≤
        calibratedDistanceAllowance (E.observed.member a).activity.ν χ α C.δ₀ C.δT H b

theorem chart_event (i : Fin (N a)) (j₀ : J) {χ α b : ℝ}
    (hα : 0 < α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration E a i χ α j₀) (hH : 0 < H)
    (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0)
    (hb : 0 ≤ b) (hbpos : 0 < C.δT → 0 < b) :
    ∃ D : CalibratedWindow hB H (E.observed.member a).activity.ν χ α,
      D.X = cappedActivity (fun t ω ↦ activity E.observed a t ω i) α H ∧
      D.U = (fun t ω ↦ nativeBoundedTarget E a t ω i) ∧
      ∃ F : Set Ω, μ.real F ≤ min 1 (C.εenv + calibratedFailureAllowance
        (E.observed.member a).activity.ν χ α C.δT H b) ∧
      ∀ᵐ ω ∂μ, ω ∉ F → ∀ t ≤ D.τ ω,
        |calibratedTransform (E.observed.member a).activity.ν χ (C.refTarget i) (D.X t ω) -
          reflectedBrownianPath (calibratedTransform (E.observed.member a).activity.ν χ
            (C.refTarget i) (min (C.xstar i) α))
            (fun s ↦ zeroBrownian (hB.brownian D.j₀) s ω)
            (zeroBrownian_continuous (hB.brownian D.j₀) ω) t| ≤
          calibratedDistanceAllowance (E.observed.member a).activity.ν χ α C.δ₀ C.δT H b := by
  obtain ⟨D, hX, hU⟩ := native_calibrated_window E a i j₀ hα.le hχ hc H
    (by rw [C.lower]; rfl) (C.upper _)
  obtain ⟨G, _, hmass, hg⟩ := C.target_event hψ
  refine ⟨D, hX, hU, calibrated_window_distance_from hH
    (E.observed.member a).activity.ν_pos hα hχ (C.refTarget_nonneg i)
    ⟨le_min (C.xstar_nonneg i) hα.le, min_le_right _ _⟩ D G hmass
    C.δ₀_nonneg C.δT_nonneg hb hbpos ?_⟩
  filter_upwards [hg, nativeBoundedTarget_original E a] with ω hg hu hω
  constructor
  · rw [hX, cappedActivity_zero]
    have hh := abs_min_sub_min_le_max (activity E.observed a 0 ω i) α (C.xstar i) α
    simp only [sub_self, abs_zero,
      max_eq_left (abs_nonneg (activity E.observed a 0 ω i - C.xstar i))] at hh
    exact hh.trans (hg hω i).1
  · intro t ht
    rw [hU]
    change |nativeBoundedTarget E a t ω i - C.refTarget i| ≤ C.δT
    rw [hu t i]
    exact (hg hω i).2 t ht

end ProbeData
end
end MindFormal.A716RecallConsumers
