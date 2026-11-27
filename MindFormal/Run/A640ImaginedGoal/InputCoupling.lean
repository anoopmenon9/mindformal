import MindFormal.Run.A640ImaginedGoal.Family
import MindFormal.Run.GroupsWorld.InputAeLocality
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Stopped comparison of different drift families on the same original
Brownian ground, with arbitrary common state-dependent Hilbert loading.
This fixed-receipt result does not assume or identify endogenous histories. -/
namespace MindFormal.A640ImaginedGoal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration
open scoped NNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d e : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}
  {u q v p : ℝ≥0 → Ω → C → ℝ}

omit mΩ in
theorem predictable_zero (t : ℝ≥0) (ω : Ω) :
    boundedPredVersion 1 (fun _ _ ↦ (0 : C → ℝ)) (t, ω) = 0 := by
  simp only [boundedPredVersion, predVersion, diffQuot, runInt, integral_zero,
    sub_zero, smul_zero]
  rw [tendsto_const_nhds.limUnder_eq]
  exact clampBox_of_mem (by simp)

set_option maxHeartbeats 1000000 in
-- Compare both cutoff families and then remove both receipt localizations.
theorem fixed_receipt_unfocused [ℱ.IsRightContinuous]
    (r : NativeInputRealization d a hB H s₀ u q)
    (r' : NativeInputRealization e a hB H s₀ v p)
    (hcoeff : ∀ u s, assembledDrift d u 0 s = assembledDrift e u 0 s)
    (hu : Progressive ℱ u) (hv : Progressive ℱ v)
    (hlocalu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hlocalv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hagree : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ≥0 ∂timeMeasure, (t : WithTop ℝ≥0) ≤ τ ω →
      u t ω = v t ω ∧ q t ω = 0 ∧ p t ω = 0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → r.path t ω = r'.path t ω := by
  have he (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      (r.bounded k).path t ω = (r'.bounded k).path t ω := by
    apply (r.bounded k).eq_of_agree_until (r'.bounded k) hτ hnull
    apply ae_predMeasure_of_ae_all hnull
    filter_upwards [hagree] with ω hω t ht
    have hu' : boundedPredVersion k (fun s ω ↦ clampBox k (u s ω)) (t, ω) =
        boundedPredVersion k (fun s ω ↦ clampBox k (v s ω)) (t, ω) := by
      apply boundedPredVersion_congr_ae k (a := t) ?_ le_rfl
      filter_upwards [hω] with s hs hst
      exact congrArg (clampBox k) (hs ((WithTop.coe_le_coe.mpr hst.2).trans ht)).1
    have hq' : boundedPredVersion 1 q (t, ω) = 0 := by
      rw [← predictable_zero (C := C) t ω]
      apply boundedPredVersion_congr_ae 1 (a := t) ?_ le_rfl
      filter_upwards [hω] with s hs hst
      exact (hs ((WithTop.coe_le_coe.mpr hst.2).trans ht)).2.1
    have hp' : boundedPredVersion 1 p (t, ω) = 0 := by
      rw [← predictable_zero (C := C) t ω]
      apply boundedPredVersion_congr_ae 1 (a := t) ?_ le_rfl
      filter_upwards [hω] with s hs hst
      exact (hs ((WithTop.coe_le_coe.mpr hst.2).trans ht)).2.2
    rw [r.drift_eq, r'.drift_eq, r.amp_eq, r'.amp_eq, hu', hq', hp']
    exact ⟨hcoeff _ _, rfl⟩
  filter_upwards [r.identifies, r'.identifies, hlocalu, hlocalv, ae_all_iff.mpr he]
    with ω hi hi' hlu hlv heω t ht
  obtain ⟨U, hU⟩ := hlu (t + 1)
  obtain ⟨V, hV⟩ := hlv (t + 1)
  obtain ⟨k, hk⟩ := exists_nat_ge (max U V)
  have hku : (t : WithTop ℝ≥0) ≤ occupationStop u k ω :=
    (WithTop.coe_le_coe.mpr (lt_add_one t).le).trans
      (le_occupationStop_of_bound hu k ω (fun s hs ↦
        (hU s hs).trans ((le_max_left _ _).trans hk)))
  have hkv : (t : WithTop ℝ≥0) ≤ occupationStop v k ω :=
    (WithTop.coe_le_coe.mpr (lt_add_one t).le).trans
      (le_occupationStop_of_bound hv k ω (fun s hs ↦
        (hV s hs).trans ((le_max_right _ _).trans hk)))
  exact (hi k t hku).trans ((heω k t ht).trans (hi' k t hkv).symm)

end
end MindFormal.A640ImaginedGoal
