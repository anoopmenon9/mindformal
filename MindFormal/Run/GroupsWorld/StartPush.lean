import MindFormal.Run.GroupsWorld.InputPushHorizon
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The normal push for an arbitrary measurable preparation is chosen on
the same time-zero bands as the native state. -/

namespace MindFormal.GroupsWorld.NativeStartRealization
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {S T : ℝ≥0} {s₀ : Ω → MindState C n V Λ} {u q : ℝ≥0 → Ω → C → ℝ}

structure Regulator (r : NativeStartRealization d a hB T s₀ u q) where
  bounded : ∀ k, (r.bounded k).Regulator
  path : ℝ≥0 → Ω → MindState C n V Λ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous fun t ↦ path t ω
  identifies : ∀ ω t, path t ω = (bounded (startLevel s₀ ω)).path t ω

theorem exists_regulator [ℱ.IsRightContinuous]
    (r : NativeStartRealization d a hB T s₀ u q) (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) : Nonempty r.Regulator := by
  let L : ∀ k, (r.bounded k).Regulator := fun k ↦
    Classical.choice ((r.bounded k).exists_regulator hu hlocal hnull
      ((clampBox_lipschitz k).continuous.comp_stronglyMeasurable hs₀))
  let X : ℝ≥0 → Ω → MindState C n V Λ := fun t ω ↦ (L (startLevel s₀ ω)).path t ω
  refine ⟨⟨L, X, ?_, fun ω ↦ (L (startLevel s₀ ω)).continuous ω, fun _ _ ↦ rfl⟩⟩
  intro t
  have hlevel : Measurable[ℱ t] (startLevel s₀) :=
    (startLevel_measurable hs₀).mono (ℱ.mono zero_le) le_rfl
  let Y : ℕ → Ω → MindState C n V Λ := fun k ↦ (L k).path t
  have had : ∀ k, StronglyMeasurable[ℱ t] (Y k) := fun k ↦ (L k).adapted t
  let : MeasurableSpace Ω := ℱ t
  have hj : Measurable (fun p : ℕ × Ω ↦ Y p.1 p.2) :=
    measurable_from_prod_countable_right fun k ↦ (had k).measurable
  exact (hj.comp (hlevel.prodMk measurable_id)).stronglyMeasurable

theorem Regulator.eq_horizon
    {r : NativeStartRealization d a hB T s₀ u q}
    {r' : NativeStartRealization d a hB S s₀ u q}
    (L : r.Regulator) (L' : r'.Regulator)
    (hST : S ≤ T) (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ t, L.path (min t S) ω = L'.path t ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦
    (L.bounded k).eq_horizon (L'.bounded k) hST hu hlocal hnull] with ω he t
  rw [L.identifies ω _, L'.identifies ω _]
  exact he _ t

theorem Regulator.monotone
    {r : NativeStartRealization d a hB T s₀ u q} (L : r.Regulator)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, ∀ i, Monotone fun t ↦ L.path t ω i := by
  filter_upwards [ae_all_iff.mpr fun k ↦ (L.bounded k).monotone _ hu hlocal]
    with ω he i s t hst
  change L.path s ω i ≤ L.path t ω i
  rw [L.identifies ω s, L.identifies ω t]
  exact he _ i hst

end
end MindFormal.GroupsWorld.NativeStartRealization
