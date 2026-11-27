import MindFormal.Run.GroupsWorld.NativeCoefficients
import MindFormal.Tools.GroupsWorld.ProgressiveParameters
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Fixed-history progressive receipts enter the original equations through
a predictable version. The coefficient identity is proved pathwise almost
everywhere in time, while the raw receipt remains available pointwise. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem exists_native_progressive_realization
    (d : MindDriftData C n V Λ) (hd : MindCoefficientRegularity d)
    (a : NativeHSLoading C n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (u q : ℝ≥0 → Ω → C → ℝ) (hu : Progressive ℱ u) (hq : Progressive ℱ q)
    (U : ℝ≥0) (hub : ∀ t ω, ‖u t ω‖ ≤ U) (hqb : ∀ t ω, ‖q t ω‖ ≤ 1)
    {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) (hs₀2 : MemLp s₀ 2 μ) :
    ∃ c : HSLocalCoeff ℱ (CoordinateIndex C n V Λ) J,
      Nonempty (c.Realization hB H (.floor mindFloor) s₀) ∧
      (∀ z s, c.drift z s = assembledDrift d
        (boundedPredVersion U u z) (boundedPredVersion 1 q z) s) ∧
      (∀ z s, c.amp z s = a.amp (boundedPredVersion U u z, boundedPredVersion 1 q z, s)) ∧
      (∀ ω, ∀ᵐ t ∂timeMeasure, ∀ s,
        c.drift (t, ω) s = assembledDrift d (u t ω) (q t ω) s ∧
        c.amp (t, ω) s = a.amp (u t ω, q t ω, s)) := by
  have hum := measurable_progressive_path hu
  have hqm := measurable_progressive_path hq
  obtain ⟨c, hcβ, hca, hr⟩ := exists_native_realization d hd a hB
    (boundedPredVersion U u) (boundedPredVersion 1 q)
    (stronglyMeasurable_boundedPredVersion hu U hub hum)
    (stronglyMeasurable_boundedPredVersion hq 1 hqb hqm)
    U (norm_boundedPredVersion_le U u) (norm_boundedPredVersion_le 1 q)
    hnull hs₀ hs₀2
  refine ⟨c, hr, hcβ, hca, fun ω ↦ ?_⟩
  filter_upwards [ae_boundedPredVersion_eq hub hum ω,
    ae_boundedPredVersion_eq (U := 1) hqb hqm ω]
    with t hut hqt s
  rw [hcβ, hca, hut, hqt]
  exact ⟨rfl, rfl⟩

end
end MindFormal.GroupsWorld
