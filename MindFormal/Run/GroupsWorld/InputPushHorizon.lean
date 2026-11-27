import MindFormal.Run.GroupsWorld.InputPush
import MindFormal.Tools.GroupsWorld.LocalPushHorizon
import MindFormal.Run.GroupsWorld.NativeHorizon
set_option linter.style.header false

/-! Receipt-localized regulators agree under restriction of the native
equation to an earlier horizon. -/

namespace MindFormal.GroupsWorld.NativeInputRealization
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {S T : ℝ≥0} {s₀ : Ω → MindState C n V Λ} {u q : ℝ≥0 → Ω → C → ℝ}

theorem Regulator.eq_horizon
    {r : NativeInputRealization d a hB T s₀ u q}
    {r' : NativeInputRealization d a hB S s₀ u q}
    (L : r.Regulator) (L' : r'.Regulator)
    (hST : S ≤ T) (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ t, L.path (min t S) ω = L'.path t ω := by
  have hc (k : ℕ) := (L.bounded k).eq_horizon (L'.bounded k) hST hnull
    (fun z x ↦ (r.drift_eq k z x).trans (r'.drift_eq k z x).symm)
    (fun z x ↦ (r.amp_eq k z x).trans (r'.amp_eq k z x).symm)
  filter_upwards [L.identifies, L'.identifies, hlocal, ae_all_iff.mpr hc]
    with ω hi hi' hl he t
  obtain ⟨k, hk⟩ := occupationStop_coverage hu ω hl t
  exact (hi k _ ((WithTop.coe_le_coe.mpr (min_le_left t S)).trans hk.le)).trans
    ((he k t).trans (hi' k t hk.le).symm)

end
end MindFormal.GroupsWorld.NativeInputRealization
