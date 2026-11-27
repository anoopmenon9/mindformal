import MindTag
import MindFormal.Run.A695GamesRoles.Passing

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise Filter Topology Page
open scoped NNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 19.20.2: the printed persistent-margin branch rules out convergence
to immediate stopping. These are actual node-conditioned native races,
with the same approached invariant encounter law and actual node selection.
Repetition supplies no further hypothesis forcing this passing probability
to zero. This conditional conclusion asserts neither an unprinted attractor
nor a trend for populations outside these sufficient conditions. -/
@[clause "19.20" 2]
theorem result_19_20_2_L697
    (E : X → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (D : ∀ x, FiniteComparison (E x) H)
    (a : A) (port : Fin (N a)) (slot : ∀ x, Fin ((D x).count a false))
    (floor : ∀ x, FloorOnly (E x))
    (laws : ℕ → Measure X) [∀ j, IsProbabilityMeasure (laws j)]
    (π : Measure X) [IsProbabilityMeasure π]
    (K : Kernel X X) [IsMarkovKernel K] (invariant : K ∘ₘ π = π)
    (approach : Tendsto (fun j ↦ totalVariation (laws j) π) atTop (𝓝 0))
    (node S : Set X) (hn : MeasurableSet node) (hS : MeasurableSet S)
    (visit : 0 < π.real node) (hq : Measurable (nativePassProbability E D a port slot))
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (budget : ∀ x ∈ S, (D x).error ≤ ε)
    (passLabel : ∀ x ∈ S, ∀ ω (hω : ω ∈ (D x).enclosure),
      ((D x).races ω hω a false).label (slot x).val = port)
    (strict : 1 / 2 < (cond π node).real S * (1 - ε)) :
    ¬ Tendsto (fun j ↦ ∫ x, nativePassProbability E D a port slot x
      ∂cond (laws j) node) atTop (𝓝 0) := by
  have late := (stationary_passing E D a port slot floor laws π K invariant approach
    node S hn hS visit hq hε hε1 budget passLabel strict).2.2.2
  intro h
  have small := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨j, hj, hs⟩ := (late.and small).exists
  exact (not_lt_of_ge hj.2.le) hs

end
end MindFormal.A695GamesRoles
