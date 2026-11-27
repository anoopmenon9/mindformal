import MindFormal.Example.A695LearningValue.NeutralSettling

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory Filter ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def pairStart : ℝ≥0 := 1 / 1000

theorem pairStart_pos : 0 < pairStart := by norm_num [pairStart]
theorem pairStart_bound : (pairStart : ℝ) ≤ 1 / 1000 := by norm_num [pairStart]

theorem pair_gap (eps : ℝ) :
    1 / 100000000 < contrast eps 0 1 pairStart 2 ∧
    contrast eps 0 1 pairStart 2 < 2001 / 100000000 ∧
    1 / 100000000 < contrast eps 1 0 pairStart 2 ∧
    contrast eps 1 0 pairStart 2 < 2001 / 100000000 := by
  have h0 := contrast_bounds eps 0 pairStart pairStart_bound (fun _ ↦ rfl) 1 (by decide)
  have h1 := contrast_bounds eps 1 pairStart pairStart_bound
    (fun hz ↦ False.elim ((ne_of_gt pairStart_pos) hz)) 0 (by decide)
  exact ⟨h0.1,h0.2,h1.1,h1.2⟩

/-- A selector is permitted to read the complete primary-input function
and the complete starting bank of this fixed instance. The two native
references give it exactly the same arguments and distinct limiting values. -/
theorem no_reduced_selector (eps : ℝ) :
    ¬ ∃ selector : (ℝ → Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ∀ winner : Fin 2, ∀ i : Fin 2,
        Tendsto (v eps winner pairStart i) atTop
          (𝓝 (selector (R eps winner pairStart).input
            (fun j ↦ v eps winner pairStart j 0) i)) := by
  rintro ⟨selector,h⟩
  have h0 := h 0 0
  have h1 := h 1 0
  simp only [initial_v] at h0 h1
  have hl0 := (value_limits eps 0 1 pairStart (by norm_num [pairStart]) (by decide)).1
  have hl1 := (value_limits eps 1 0 pairStart (by norm_num [pairStart]) (by decide)).2
  have he0 := tendsto_nhds_unique hl0 h0
  have he1 := tendsto_nhds_unique hl1 h1
  change 5+contrast eps 0 1 pairStart 2 / 2 =
    selector (fun _ _ ↦ 100) (fun _ ↦ 0) 0 at he0
  change 5-contrast eps 1 0 pairStart 2 / 2 =
    selector (fun _ _ ↦ 100) (fun _ ↦ 0) 0 at he1
  have hg := pair_gap eps
  linarith [hg.1,hg.2.2.1]

/-- Even the ordering of the two limiting values cannot be decided
from these reduced arguments. -/
theorem no_reduced_order (eps : ℝ) :
    ¬ ∃ decision : (ℝ → Fin 2 → ℝ) → (Fin 2 → ℝ) → Bool,
      ∀ winner : Fin 2,
        (decision (R eps winner pairStart).input
          (fun j ↦ v eps winner pairStart j 0) = true ↔
        ∃ L0 L1 : ℝ, Tendsto (v eps winner pairStart 0) atTop (𝓝 L0) ∧
          Tendsto (v eps winner pairStart 1) atTop (𝓝 L1) ∧ L1 < L0) := by
  rintro ⟨decision,h⟩
  have hl0 := value_limits eps 0 1 pairStart (by norm_num [pairStart]) (by decide)
  have hl1 := value_limits eps 1 0 pairStart (by norm_num [pairStart]) (by decide)
  have hg := pair_gap eps
  have hd0 := (h 0).mpr ⟨_,_,hl0.1,hl0.2,by linarith [hg.1]⟩
  have hd1 : decision (R eps 1 pairStart).input
      (fun j ↦ v eps 1 pairStart j 0) = true := by
    simp only [initial_v] at hd0 ⊢
    rw [show (R eps 1 pairStart).input = (R eps 0 pairStart).input from
      (reference_pair_same_input eps pairStart).symm]
    exact hd0
  obtain ⟨L0,L1,hL0,hL1,hLt⟩ := (h 1).mp hd1
  have he0 := tendsto_nhds_unique hl1.2 hL0
  have he1 := tendsto_nhds_unique hl1.1 hL1
  linarith [hg.2.2.1]

end
end MindFormal.A695LearningValue.Neutral
