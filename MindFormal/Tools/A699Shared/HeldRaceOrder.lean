import MindFormal.Tools.A699Shared.HeldRaceSupport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin (n + 1) → ℝ≥0 → Ω → ℝ}

/-- Unconditioned first-label mass, retaining the no-arrival mass outside
all labels. Finite ties are excluded by `held_race_no_ties`, not by a
change to the probability space. -/
def heldRaceProbability (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ)
    (H : ℝ≥0) (start α : ℝ) (T : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  μ.real ((sourcePaths hB H) ⁻¹' heldRaceEvent ν G H start α T i)

theorem heldRace_swapped_mass (hB : BrownianFiltration μ ℱ B)
    (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (start α : ℝ) (T : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) :
    μ.real ((fun ω ↦ sourcePaths hB H ω ∘ Equiv.swap i j) ⁻¹'
      heldRaceEvent ν G H start α T j) = heldRaceProbability hB ν G H start α T j :=
  congrArg ENNReal.toReal ((sourcePaths_permutation hB H (Equiv.swap i j)).measure_mem_eq
    (heldRaceEvent_measurable ν G H start α T j))

theorem heldRaceProbability_mono (hB : BrownianFiltration μ ℱ B)
    (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) {start : ℝ} (hs : 0 ≤ start)
    (α : ℝ) (T : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (hT : T j ≤ T i) :
    heldRaceProbability hB ν G H start α T j ≤ heldRaceProbability hB ν G H start α T i := by
  by_cases hij : i = j
  · subst j
    exact le_rfl
  rw [← heldRace_swapped_mass hB ν G H start α T i j]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro ω hω
  exact heldRace_swap_subset ν G H hs α T hij hT hω

/-- Strict target ordering gives strictly ordered first-label masses,
at the exact positive rate/loading/deadline and common subthreshold start.
The difference is witnessed by an explicit positive Brownian tube. -/
theorem heldRaceProbability_strict (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (T : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (hT : T j < T i) :
    heldRaceProbability hB ν G H start α T j < heldRaceProbability hB ν G H start α T i := by
  have hij : i ≠ j := by intro h; subst j; exact lt_irrefl _ hT
  have hp := heldRace_swap_difference_pos hB hν hG hH hs ha T hT
  have hr : 0 < μ.real ((sourcePaths hB H) ⁻¹' heldRaceEvent ν G H start α T i \
      (fun ω ↦ sourcePaths hB H ω ∘ Equiv.swap i j) ⁻¹' heldRaceEvent ν G H start α T j) :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hm : Measurable (fun ω ↦ sourcePaths hB H ω ∘ Equiv.swap i j) :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply _).comp (sourcePaths_measurable hB H)
  have hsub : (fun ω ↦ sourcePaths hB H ω ∘ Equiv.swap i j) ⁻¹'
      heldRaceEvent ν G H start α T j ⊆
      (sourcePaths hB H) ⁻¹' heldRaceEvent ν G H start α T i :=
    fun ω hω ↦ heldRace_swap_subset ν G H hs α T hij hT.le hω
  rw [measureReal_sdiff hsub ((heldRaceEvent_measurable ν G H start α T j).preimage hm),
    heldRace_swapped_mass hB ν G H start α T i j] at hr
  exact sub_pos.mp hr

/-- Complete matched held-race ordering: weak order, strict order and
equality of first-label probabilities are exactly those of the evaluated
targets. Clipping ties therefore remain ties, regardless of raw supports.
Sol instantiates the targets after native feature/pool evaluation; no
independence of native writers or conditioned race probabilities is used. -/
theorem held_race_order (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (T : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    let p := heldRaceProbability hB ν G H start α T
    (p i ≤ p j ↔ T i ≤ T j) ∧ (p i < p j ↔ T i < T j) ∧ (p i = p j ↔ T i = T j) := by
  intro p
  have hw (k l) := heldRaceProbability_mono hB ν G H hs α T k l
  have ht (k l) := heldRaceProbability_strict hB hν hG hH hs ha T k l
  have hle : ∀ k l, p k ≤ p l ↔ T k ≤ T l := by
    intro k l
    exact ⟨fun h ↦ le_of_not_gt fun hh ↦ (ht k l hh).not_ge h, hw l k⟩
  refine ⟨hle i j, ?_, ?_⟩
  · rw [lt_iff_not_ge, hle, not_le]
  · rw [le_antisymm_iff, hle, hle, le_antisymm_iff]

end
end MindFormal.A699Shared
