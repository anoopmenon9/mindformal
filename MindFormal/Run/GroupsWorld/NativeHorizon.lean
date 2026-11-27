import MindFormal.Run.GroupsWorld.StartProperties
import MindFormal.Tools.GroupsWorld.LocalHorizon
set_option linter.style.header false

/-! Native fixed-history continuations on nested horizons agree on their
common physical interval, with arbitrary measurable preparation and raw
locally bounded progressive receipts. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {S T : ℝ≥0} {s₀ : Ω → MindState C n V Λ} {u q : ℝ≥0 → Ω → C → ℝ}

theorem NativeInputRealization.eq_horizon
    (r : NativeInputRealization d a hB T s₀ u q)
    (r' : NativeInputRealization d a hB S s₀ u q)
    (hST : S ≤ T) (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ t, r.path (min t S) ω = r'.path t ω := by
  have hc (k : ℕ) := (r.bounded k).eq_horizon (r'.bounded k) hST hnull
    (fun z x ↦ (r.drift_eq k z x).trans (r'.drift_eq k z x).symm)
    (fun z x ↦ (r.amp_eq k z x).trans (r'.amp_eq k z x).symm)
  filter_upwards [r.identifies, r'.identifies, hlocal, ae_all_iff.mpr hc]
    with ω hi hi' hl he t
  obtain ⟨k, hk⟩ := occupationStop_coverage hu ω hl t
  exact (hi k _ ((WithTop.coe_le_coe.mpr (min_le_left t S)).trans hk.le)).trans
    ((he k t).trans (hi' k t hk.le).symm)

theorem NativeStartRealization.eq_horizon
    (r : NativeStartRealization d a hB T s₀ u q)
    (r' : NativeStartRealization d a hB S s₀ u q)
    (hST : S ≤ T) (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ t, r.path (min t S) ω = r'.path t ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦
    (r.bounded k).eq_horizon (r'.bounded k) hST hu hlocal hnull] with ω he t
  rw [r.identifies ω _, r'.identifies ω _]
  exact he _ t

end
end MindFormal.GroupsWorld
