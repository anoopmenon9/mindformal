import MindFormal.Tools.A709HeldConcepts.RaceEvents
import MindFormal.Tools.A699Shared.HeldRaceAtoms
set_option linter.style.header false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory A699Shared
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

/-- G09's original Brownian tubes also give positive no-arrival mass;
the label probabilities remain a strict subprobability distribution. -/
theorem held_no_arrival {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin (m + 1) → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G) (H : ℝ≥0)
    {start α : ℝ} (hs : 0 ≤ start) (ha : start < α) (T : Fin (m + 1) → ℝ) :
    0 < 1 - ∑ i, heldRaceProbability hB ν G H start α T i := by
  choose c hc0 hc using fun i ↦ held_constant_control ν H hs (T i)
  let δ := (α - start) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr ha) (by norm_num)
  have hda : start + 2 * δ < α := by dsimp [δ]; linarith
  have hpos : 0 < μ {ω | ∀ i, heldTimes hB ν G H start α T i ω = ∞} := by
    apply (original_loaded_tube hB hG H c hc0 hδ).trans_le
    apply measure_mono
    intro ω hω i
    have hn : ¬ heldTimes hB ν G H start α T i ω ≤ H := by
      intro hi
      obtain ⟨t, ht⟩ := (compactFirstHit_horizon_iff H α _).mp hi
      have he := held_driver_bound H.coe_nonneg ν (T i) hs hδ.le
        (loadedCompactPath G H (sourcePaths hB H ω i)) (c i)
        (fun s ↦ by
          rw [loadedCompactPath_zero, hc0 i, sub_zero, sub_zero]
          exact hω i s) t
      have hu := (abs_le.mp he).2
      rw [hc i t] at hu
      change α ≤ scalarOU H.coe_nonneg ν (T i) start
        (loadedCompactPath G H (sourcePaths hB H ω i)) t at ht
      linarith
    exact (compactFirstHit_finite_or_top H α
      (heldPath ν G H (T i) start (sourcePaths hB H ω i))).resolve_left hn
  have hp : 0 < μ.real {ω | ∀ i, heldTimes hB ν G H start α T i ω = ∞} :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hm := finite_race_partition (heldTimes hB ν G H start α T)
    (heldTimes_measurable hB ν G H start α T) H
    (held_race_no_ties hB hν hG H hs ha T)
    (fun ω i ↦ compactFirstHit_finite_or_top H α
      (heldPath ν G H (T i) start (sourcePaths hB H ω i))) ENNReal.coe_ne_top
  have he i : μ.real (strictFirst (heldTimes hB ν G H start α T) i H) =
      heldRaceProbability hB ν G H start α T i := rfl
  simpa only [hm, he] using hp

end
end MindFormal.A709HeldConcepts
