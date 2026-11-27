import MindFormal.Run.GroupsWorld.StartPush
import MindFormal.Run.GroupsWorld.GlobalContinuation
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! One continuous adapted original normal push on all finite windows.
Finite variation is local and is proved from the constructed regulators. -/

namespace MindFormal.GroupsWorld.NativeGlobalRealization
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {s₀ : Ω → MindState C n V Λ} {u q : ℝ≥0 → Ω → C → ℝ}

structure Regulator (r : NativeGlobalRealization d a hB s₀ u q) where
  finite : ∀ k, (r.finite k).Regulator
  path : ℝ≥0 → Ω → MindState C n V Λ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous fun t ↦ path t ω
  identifies : ∀ᵐ ω ∂μ, ∀ (k : ℕ) (t : ℝ≥0), t ≤ k → path t ω = (finite k).path t ω

theorem exists_regulator [ℱ.IsRightContinuous]
    (r : NativeGlobalRealization d a hB s₀ u q) (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) : Nonempty r.Regulator := by
  let L : ∀ k, (r.finite k).Regulator := fun k ↦
    Classical.choice ((r.finite k).exists_regulator hu hlocal hnull hs₀)
  have hc : ∀ k l : ℕ, k ≤ l → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ (k : ℝ≥0) → (L k).path t ω = (L l).path t ω := by
    intro k l hkl
    have he := (L l).eq_horizon (L k) (by exact_mod_cast hkl) hu hlocal hnull
    filter_upwards [he] with ω hω t ht
    have htk : t ≤ (k : ℝ≥0) := WithTop.coe_le_coe.mp ht
    have he' : (L l).path t ω = (L k).path t ω := by
      simpa only [min_eq_left htk] using hω t
    exact he'.symm
  have hcover : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ, (T : WithTop ℝ≥0) < (k : ℝ≥0) := by
    apply Eventually.of_forall
    intro _ T
    obtain ⟨k, hk⟩ := exists_nat_gt T
    exact ⟨k, WithTop.coe_lt_coe.mpr hk⟩
  obtain ⟨X, ha, hc, hi⟩ := exists_continuous_state_pasting hnull
    (fun k ↦ (L k).path) (fun k _ ↦ ((k : ℝ≥0) : WithTop ℝ≥0))
    (fun k ↦ (L k).adapted) (fun k ↦ .of_forall (L k).continuous) hcover hc
  exact ⟨⟨L, X, ha, hc, by
    filter_upwards [hi] with ω hω k t ht
    exact hω k t (WithTop.coe_le_coe.mpr ht)⟩⟩

theorem Regulator.monotone
    {r : NativeGlobalRealization d a hB s₀ u q} (L : r.Regulator)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, ∀ i, Monotone fun t ↦ L.path t ω i := by
  filter_upwards [L.identifies, ae_all_iff.mpr fun k ↦ (L.finite k).monotone hu hlocal]
    with ω hi hm i s t hst
  obtain ⟨k, hk⟩ := exists_nat_ge t
  change L.path s ω i ≤ L.path t ω i
  rw [hi k s (hst.trans hk), hi k t hk]
  exact hm k i hst

theorem Regulator.boundedVariation
    {r : NativeGlobalRealization d a hB s₀ u q} (L : r.Regulator)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, ∀ i H, BoundedVariationOn (fun t ↦ L.path t ω i) (Icc 0 H) := by
  filter_upwards [L.monotone hu hlocal] with ω hm i H
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_pi_iff.mp (L.continuous ω) i).continuousOn)
  exact (hm i).monotoneOn (Icc 0 H) |>.boundedVariationOn hM

end
end MindFormal.GroupsWorld.NativeGlobalRealization
