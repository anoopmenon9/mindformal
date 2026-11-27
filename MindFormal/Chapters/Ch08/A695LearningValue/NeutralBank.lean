import MindFormal.Example.A695LearningValue.NeutralTaylor
import MindFormal.Example.A695LearningValue.NeutralFocusRecords
import MindFormal.Example.A695LearningValue.NeutralNonIdentification
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory Filter ValueWitnesses.NeutralFocus Asymptotics
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem no_action_record (eps : ℝ) (winner : Fin 2) (a H : ℝ≥0) (m : ℕ) :
    (((R eps winner a).native H false).search m).event = none := by
  induction m with
  | zero => exact reference_no_action eps winner a H
  | succ m ih => exact ((R eps winner a).native H false).terminal m ih

/-- P: the explicitly constructed two-primary-content family, with any
strictly positive original independent additive amplitude. C: VH1.6's
complete native zero-bank reference, its full IV/V records, global I/II/D4
enclosure, the cubic coefficient and the evaluated persistent contrast and
both limiting values. The references retain both relation writers and all
III credit; no pulse, presence schedule or learned value is supplied.
Limits concern the deterministic reference. Finite original-noise transfer
has the separate H11 state and record clearance hypotheses. -/
@[clause "13.14" 4]
theorem result_13_14_4_L698 (eps : ℝ) (heps : 0 < eps) :
    InstanceAdmission (mind eps) ∧
    (R eps 0 0).start.val = (fun _ ↦ 0) ∧
    (∀ t, (R eps 0 0).input t = fun _ ↦ 100) ∧
    (∀ H : ℝ≥0, ∀ m : ℕ, (((R eps 0 0).native H true).search m).event =
      if (m : ℝ)*3 ≤ H then some ((m : ℝ)*3,0) else none) ∧
    (∀ H : ℝ≥0, ∀ m : ℕ, (((R eps 0 0).native H false).search m).event = none) ∧
    (∀ t, 0 ≤ t → ∀ i,
      (0 ≤ x eps 0 0 i t ∧ x eps 0 0 i t ≤ 1) ∧
      (0 ≤ r eps 0 0 i t ∧ r eps 0 0 i t ≤ 1) ∧
      ∀ j, |w eps 0 0 i j t| ≤ 2) ∧
    (∀ t, 2 ≤ t → ∀ i, cap (r eps 0 0 i t) = 1/10) ∧
    ((fun t ↦ contrast eps 0 1 0 t-(1/48000)*t^3) =O[𝓝[≥] (0 : ℝ)]
      (fun t ↦ t^4)) ∧
    (1/100000000 < contrast eps 0 1 0 2 ∧
      contrast eps 0 1 0 2 < 2001/100000000) ∧
    (∀ t, 2 ≤ t → contrast eps 0 1 0 t = contrast eps 0 1 0 2) ∧
    Tendsto (v eps 0 0 0) atTop (𝓝 (5+contrast eps 0 1 0 2/2)) ∧
    Tendsto (v eps 0 0 1) atTop (𝓝 (5-contrast eps 0 1 0 2/2)) := by
  refine ⟨admitted heps,?_,nativeReference_input eps 0 0,
    focus_record eps 0 0 (by norm_num) (fun _ ↦ rfl),no_action_record eps 0 0,?_,
    (fun _ ht ↦ saturated eps 0 0 (by norm_num) ht),
    contrast_neutral_expansion eps,?_,?_,?_,?_⟩
  · funext c
    rcases c with w | (i | (b | r)) <;> simp [R,nativeReference,initial]
  · intro t ht i
    exact ⟨x_bounds eps 0 0 (by norm_num) i ht,
      r_bounds eps 0 0 (by norm_num) i ht,w_global eps 0 0 (by norm_num) ht i⟩
  · exact contrast_bounds eps 0 0 (by norm_num) (fun _ ↦ rfl) 1 (by decide)
  · exact fun _ ht ↦ contrast_settled eps 0 1 0 (by norm_num) ht
  · exact (value_limits eps 0 1 0 (by norm_num) (by decide)).1
  · exact (value_limits eps 0 1 0 (by norm_num) (by decide)).2

/-- P: one fixed admitted instance and two native histories differing
only in the independently admitted initial activity coordinate. C: their
complete primary inputs and zero starting banks agree, both references
converge, and no function of those reduced data selects their banks or
even their final ordering. The complete entering state is not excluded
from a different selector. No noisy infinite-time convergence is claimed. -/
@[clause "13.14" 13]
theorem result_13_14_13_L698 (eps : ℝ) (heps : 0 < eps) :
    InstanceAdmission (mind eps) ∧
    (R eps 0 pairStart).input = (R eps 1 pairStart).input ∧
    (∀ winner i, v eps winner pairStart i 0 = 0) ∧
    (∀ winner, Tendsto (v eps winner pairStart winner) atTop
      (𝓝 (5+contrast eps winner (1-winner) pairStart 2/2)) ∧
      Tendsto (v eps winner pairStart (1-winner)) atTop
        (𝓝 (5-contrast eps winner (1-winner) pairStart 2/2))) ∧
    (¬ ∃ selector : (ℝ → Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ∀ winner i, Tendsto (v eps winner pairStart i) atTop
        (𝓝 (selector (R eps winner pairStart).input
          (fun j ↦ v eps winner pairStart j 0) i))) ∧
    (¬ ∃ decision : (ℝ → Fin 2 → ℝ) → (Fin 2 → ℝ) → Bool,
      ∀ winner, (decision (R eps winner pairStart).input
        (fun j ↦ v eps winner pairStart j 0) = true ↔
        ∃ L0 L1 : ℝ, Tendsto (v eps winner pairStart 0) atTop (𝓝 L0) ∧
          Tendsto (v eps winner pairStart 1) atTop (𝓝 L1) ∧ L1 < L0)) := by
  refine ⟨admitted heps,reference_pair_same_input eps pairStart,
    (fun winner i ↦ initial_v eps winner pairStart i),?_,
    no_reduced_selector eps,no_reduced_order eps⟩
  intro winner
  apply value_limits eps winner (1-winner) pairStart (by norm_num [pairStart])
  fin_cases winner <;> decide

end
end MindFormal.A695LearningValue.Neutral
