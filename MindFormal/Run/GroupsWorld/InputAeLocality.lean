import MindFormal.Run.GroupsWorld.GlobalContinuation
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Native equations ignore time-null changes to a progressive program.
Pointwise receipt records remain separate: this lemma changes only equation
integrands and never identifies raw singleton-time observations. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}
  {u q v p : ℝ≥0 → Ω → C → ℝ}

theorem NativeInputRealization.eq_of_ae_agree_until [ℱ.IsRightContinuous]
    (r : NativeInputRealization d a hB H s₀ u q)
    (r' : NativeInputRealization d a hB H s₀ v p)
    (hu : Progressive ℱ u) (hv : Progressive ℱ v)
    (hlocalu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hlocalv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hagree : ∀ᵐ ω ∂μ, ∀ᵐ (t : ℝ≥0) ∂timeMeasure, (t : WithTop ℝ≥0) ≤ τ ω →
      u t ω = v t ω ∧ q t ω = p t ω) :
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
    have hq' : boundedPredVersion 1 q (t, ω) = boundedPredVersion 1 p (t, ω) := by
      apply boundedPredVersion_congr_ae 1 (a := t) ?_ le_rfl
      filter_upwards [hω] with s hs hst
      exact (hs ((WithTop.coe_le_coe.mpr hst.2).trans ht)).2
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

theorem NativeStartRealization.eq_of_ae_agree_until [ℱ.IsRightContinuous]
    (r : NativeStartRealization d a hB H s₀ u q)
    (r' : NativeStartRealization d a hB H s₀ v p)
    (hu : Progressive ℱ u) (hv : Progressive ℱ v)
    (hlocalu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hlocalv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hagree : ∀ᵐ ω ∂μ, ∀ᵐ (t : ℝ≥0) ∂timeMeasure, (t : WithTop ℝ≥0) ≤ τ ω →
      u t ω = v t ω ∧ q t ω = p t ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → r.path t ω = r'.path t ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦ (r.bounded k).eq_of_ae_agree_until
    (r'.bounded k) hu hv hlocalu hlocalv hτ hnull hagree] with ω he t ht
  rw [r.identifies ω t, r'.identifies ω t]
  exact he _ t ht

theorem NativeGlobalRealization.eq_of_ae_agree_until [ℱ.IsRightContinuous]
    (r : NativeGlobalRealization d a hB s₀ u q)
    (r' : NativeGlobalRealization d a hB s₀ v p)
    (hu : Progressive ℱ u) (hv : Progressive ℱ v)
    (hlocalu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hlocalv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hagree : ∀ᵐ ω ∂μ, ∀ᵐ (t : ℝ≥0) ∂timeMeasure, (t : WithTop ℝ≥0) ≤ τ ω →
      u t ω = v t ω ∧ q t ω = p t ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → r.path t ω = r'.path t ω := by
  have hc (k : ℕ) := (r.finite k).eq_of_ae_agree_until (r'.finite k)
    hu hv hlocalu hlocalv hτ hnull hagree
  filter_upwards [r.identifies, r'.identifies, ae_all_iff.mpr hc] with ω hi hi' he t ht
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact (hi k t hk).trans ((he k t ht).trans (hi' k t hk).symm)

end
end MindFormal.GroupsWorld
