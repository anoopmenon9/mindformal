import MindFormal.Run.GroupsWorld.InputProperties
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Causal locality for locally bounded progressive inputs, including their
pointwise raw values at the switch. The equations read predictable versions
and the comparison stays on the common original Brownian ground. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}
  {u q v p : ℝ≥0 → Ω → C → ℝ}

namespace NativeInputRealization

set_option maxHeartbeats 800000 in
-- Both raw progressive receipts are compared before the same original stopping time.
theorem eq_of_agree_until [ℱ.IsRightContinuous]
    (r : NativeInputRealization d a hB H s₀ u q)
    (r' : NativeInputRealization d a hB H s₀ v p)
    (hu : Progressive ℱ u) (hv : Progressive ℱ v)
    (hlocalu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hlocalv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hagree : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      u t ω = v t ω ∧ q t ω = p t ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → r.path t ω = r'.path t ω := by
  have he (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      (r.bounded k).path t ω = (r'.bounded k).path t ω := by
    apply (r.bounded k).eq_of_agree_until (r'.bounded k) hτ hnull
    apply ae_predMeasure_of_ae_all hnull
    filter_upwards [hagree] with ω hω t ht
    have hu' : boundedPredVersion k (fun s ω ↦ clampBox k (u s ω)) (t, ω) =
        boundedPredVersion k (fun s ω ↦ clampBox k (v s ω)) (t, ω) :=
      boundedPredVersion_congr k (fun s hs ↦ congrArg (clampBox k)
        (hω s ((WithTop.coe_le_coe.mpr hs).trans ht)).1) le_rfl
    have hq' : boundedPredVersion 1 q (t, ω) = boundedPredVersion 1 p (t, ω) :=
      boundedPredVersion_congr 1 (fun s hs ↦
        (hω s ((WithTop.coe_le_coe.mpr hs).trans ht)).2) le_rfl
    rw [r.drift_eq, r'.drift_eq, r.amp_eq, r'.amp_eq, hu', hq']
    exact ⟨rfl, rfl⟩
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

end NativeInputRealization
end
end MindFormal.GroupsWorld
