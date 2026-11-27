import MindFormal.Tools.GroupsWorld.HilbertCutoffSystem
import MindFormal.Tools.GroupsWorld.Projection
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Pasting finite-horizon cutoff solutions and transferring every
uniform subsystem moment to their actual limiting path. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I K : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Fintype K]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

omit mΩ [Fintype K] in
theorem exitTime_eq_top_of_frozen {Z : ℝ≥0 → Ω → I → ℝ} {T R : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) (hf : ∀ t, Z t ω = Z (min t T) ω)
    (hT : (T : WithTop ℝ≥0) < exitTime Z R ω) : exitTime Z R ω = ⊤ := by
  have hn : ¬ ∃ s, (R : ℝ) ≤ ‖Z s ω‖ := by
    rintro ⟨s, hs⟩
    apply (not_le.mpr hT)
    apply (exitTime_le_iff hc T).mpr
    exact ⟨min s T, min_le_right _ _, by rw [← hf s]; exact hs⟩
  simp only [exitTime, ite_eq_right hn]

omit [Fintype K] in
theorem exists_frozen_state_pasting
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (Z : ℕ → ℝ≥0 → Ω → I → ℝ) (T : ℝ≥0)
    (ha : ∀ n, StronglyAdapted ℱ (Z n))
    (hc : ∀ n ω, Continuous fun t ↦ Z n t ω)
    (hf : ∀ n, ∀ᵐ ω ∂μ, ∀ t, Z n t ω = Z n (min t T) ω)
    (hcover : ∀ᵐ ω ∂μ, ∃ n : ℕ, (T : WithTop ℝ≥0) < exitTime (Z n) n ω)
    (hcons : ∀ n m : ℕ, n ≤ m → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ exitTime (Z n) n ω → Z n t ω = Z m t ω) :
    ∃ X : ℝ≥0 → Ω → I → ℝ, StronglyAdapted ℱ X ∧
      (∀ ω, Continuous fun t ↦ X t ω) ∧
      (∀ᵐ ω ∂μ, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ exitTime (Z n) n ω →
        X t ω = Z n t ω) ∧
      (∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t, X t ω = Z n t ω) := by
  have hcover' : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ n : ℕ,
      (H : WithTop ℝ≥0) < exitTime (Z n) n ω := by
    filter_upwards [hcover, ae_all_iff.mpr hf] with ω ⟨n, hn⟩ hfω H
    refine ⟨n, ?_⟩
    rw [exitTime_eq_top_of_frozen (hc n ω) (hfω n) hn]
    exact WithTop.coe_lt_top H
  obtain ⟨X, hXa, hXc, hread⟩ := exists_continuous_state_pasting hnull Z
    (fun n ↦ exitTime (Z n) n) ha (fun n ↦ .of_forall (hc n)) hcover' hcons
  refine ⟨X, hXa, hXc, hread, ?_⟩
  have hcons' : ∀ n m : ℕ, ∀ᵐ ω ∂μ, n ≤ m → ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ exitTime (Z n) n ω → Z n t ω = Z m t ω := by
    intro n m
    by_cases h : n ≤ m
    · exact (hcons n m h).mono fun _ hω _ ↦ hω
    · exact .of_forall fun _ hnm ↦ (h hnm).elim
  filter_upwards [hcover, ae_all_iff.mpr hf, hread,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hcons' n)] with ω ⟨n, hn⟩ hfω hrω hcoω
  have ht := exitTime_eq_top_of_frozen (hc n ω) (hfω n) hn
  filter_upwards [eventually_ge_atTop n] with m hm t
  exact (hrω n t (by rw [ht]; exact le_top)).trans
    (hcoω n m hm t (by rw [ht]; exact le_top))

omit [Fintype K] in
theorem moment_bound_of_stable_pasting {Z : ℕ → ℝ≥0 → Ω → I → ℝ}
    {X : ℝ≥0 → Ω → I → ℝ} {T : ℝ≥0} {M : ℝ≥0∞}
    (ha : ∀ n, StronglyAdapted ℱ (Z n))
    (hc : ∀ n ω, Continuous fun t ↦ Z n t ω)
    (hstable : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t, X t ω = Z n t ω)
    (hb : ∀ n, ∫⁻ ω, (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2 ∂μ ≤ M) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ ≤ M := by
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2) μ :=
    fun n ↦ (aemeasurable_iSup_le
      (fun t ↦ ((ha n t).mono (ℱ.le t)).measurable.enorm) (.of_forall (hc n)) T).pow_const 2
  calc
    _ = ∫⁻ ω, liminf (fun n : ℕ ↦ (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hstable] with ω hω
      apply (Tendsto.liminf_eq _).symm
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with n hn
      simp only [← hn]
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ ω, (⨆ t ≤ T, ‖Z n t ω‖ₑ) ^ 2 ∂μ) atTop :=
      lintegral_liminf_le' hmeas
    _ ≤ M := liminf_le_of_frequently_le' (.of_forall hb)

omit [Fintype I] in
theorem projected_moment_bound_of_stable_pasting (e : K → I)
    {Z : ℕ → ℝ≥0 → Ω → I → ℝ} {X : ℝ≥0 → Ω → I → ℝ}
    {T : ℝ≥0} {M : ℝ≥0∞} (ha : ∀ n, StronglyAdapted ℱ (Z n))
    (hc : ∀ n ω, Continuous fun t ↦ Z n t ω)
    (hstable : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t, X t ω = Z n t ω)
    (hb : ∀ n, ∫⁻ ω, (⨆ t ≤ T, ‖stateSelect e (Z n t ω)‖ₑ) ^ 2 ∂μ ≤ M) :
    ∫⁻ ω, (⨆ t ≤ T, ‖stateSelect e (X t ω)‖ₑ) ^ 2 ∂μ ≤ M := by
  apply moment_bound_of_stable_pasting
    (fun n t ↦ (stateSelect e).continuous.comp_stronglyMeasurable (ha n t))
    (fun n ω ↦ (stateSelect e).continuous.comp (hc n ω)) _ hb
  filter_upwards [hstable] with ω hω
  filter_upwards [hω] with n hn t
  rw [hn t]

end
end MindFormal.GroupsWorld
