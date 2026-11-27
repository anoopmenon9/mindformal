import MindFormal.Run.GroupsWorld.StartProperties
import MindFormal.Run.GroupsWorld.InputLocality
set_option linter.style.header false

/-! Uniqueness and stopped causality for arbitrary measurable preparations.
The countable initial bands are known at zero and preserve original drivers. -/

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

namespace NativeStartRealization

theorem unique [ℱ.IsRightContinuous]
    (r r' : NativeStartRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ t, r.path t ω = r'.path t ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦
    (r.bounded k).unique (r'.bounded k) hu hlocal hnull] with ω he t
  rw [r.identifies ω t, r'.identifies ω t]
  exact he _ t

theorem eq_of_agree_until [ℱ.IsRightContinuous]
    (r : NativeStartRealization d a hB H s₀ u q)
    (r' : NativeStartRealization d a hB H s₀ v p)
    (hu : Progressive ℱ u) (hv : Progressive ℱ v)
    (hlocalu : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hlocalv : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖v t ω‖ ≤ R)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hagree : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      u t ω = v t ω ∧ q t ω = p t ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → r.path t ω = r'.path t ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦ (r.bounded k).eq_of_agree_until
    (r'.bounded k) hu hv hlocalu hlocalv hτ hnull hagree] with ω he t ht
  rw [r.identifies ω t, r'.identifies ω t]
  exact he _ t ht

end NativeStartRealization
end
end MindFormal.GroupsWorld
