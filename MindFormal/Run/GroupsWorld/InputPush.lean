import MindFormal.Run.GroupsWorld.InputRealization
import MindFormal.Tools.GroupsWorld.PushTransfer
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Actual native regulators after progressive receipt localization.
Raw point values remain in the observation record; predictable versions are
used only for the equation's original stochastic and time integrals. -/

namespace MindFormal.GroupsWorld.NativeInputRealization
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ} {u q : ℝ≥0 → Ω → C → ℝ}

structure Regulator (r : NativeInputRealization d a hB H s₀ u q) where
  bounded : ∀ k, (r.bounded k).Regulator
  path : ℝ≥0 → Ω → MindState C n V Λ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous fun t ↦ path t ω
  identifies : ∀ᵐ ω ∂μ, ∀ (k : ℕ) (t : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ occupationStop u k ω → path t ω = (bounded k).path t ω

theorem exists_regulator [ℱ.IsRightContinuous]
    (r : NativeInputRealization d a hB H s₀ u q) (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) : Nonempty r.Regulator := by
  let L : ∀ k, (r.bounded k).Regulator := fun k ↦
    Classical.choice ((r.bounded k).exists_regulator hnull hs₀)
  have hc (k l : ℕ) (hkl : k ≤ l) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ occupationStop u k ω → (L k).path t ω = (L l).path t ω := by
    apply (L k).eq_of_agree_until (L l) (isStoppingTime_occupationStop hu k) hnull
    filter_upwards [ae_capped_predVersion_eq_predMeasure (μ := μ) hu
      (show (k : ℝ≥0) ≤ l by exact_mod_cast hkl) H] with z hz ht
    rw [r.drift_eq k, r.drift_eq l, r.amp_eq k, r.amp_eq l, hz ht]
    exact ⟨rfl, rfl⟩
  have hcover : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ,
      (T : WithTop ℝ≥0) < occupationStop u k ω := by
    filter_upwards [hlocal] with ω hω T
    exact occupationStop_coverage hu ω hω T
  obtain ⟨X, ha, hc, hi⟩ := exists_continuous_state_pasting hnull
    (fun k ↦ (L k).path) (fun k ↦ occupationStop u k)
    (fun k ↦ (L k).adapted) (fun k ↦ .of_forall (L k).continuous) hcover hc
  exact ⟨⟨L, X, ha, hc, hi⟩⟩

theorem Regulator.monotone (r : NativeInputRealization d a hB H s₀ u q)
    (L : r.Regulator) (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, ∀ i, Monotone fun t ↦ L.path t ω i := by
  filter_upwards [L.identifies, hlocal, ae_all_iff.mpr fun k ↦ (L.bounded k).monotone]
    with ω hi hl hm i s t hst
  obtain ⟨k, hk⟩ := occupationStop_coverage hu ω hl t
  change L.path s ω i ≤ L.path t ω i
  rw [hi k s ((WithTop.coe_le_coe.mpr hst).trans hk.le), hi k t hk.le]
  exact hm k i hst

end
end MindFormal.GroupsWorld.NativeInputRealization
