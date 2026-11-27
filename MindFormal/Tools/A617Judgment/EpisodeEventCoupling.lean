import MindFormal.Tools.A617Judgment.EpisodeFiniteOccupation
import MindFormal.Tools.JudgmentMargins.Calculus
import Mathlib.Dynamics.Ergodic.MeasurePreserving
set_option linter.style.header false

/-! Coupling the episode marginal and original innovation event charges
their failure bills once and requires no independence of the events. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem pair_event_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S T : Set Ω) (hS : MeasurableSet S) (hT : MeasurableSet T) {a b : ℝ}
    (hpS : 1 - a ≤ μ.real S) (hpT : 1 - b ≤ μ.real T) :
    1-min 1 (a+b) ≤ μ.real (S∩T) := by
  have hcS := probReal_add_probReal_compl (μ := μ) hS
  have hcT := probReal_add_probReal_compl (μ := μ) hT
  have hu := measureReal_union_le (μ := μ) Sᶜ Tᶜ
  have hc := probReal_add_probReal_compl (μ := μ) (hS.inter hT)
  rw [compl_inter] at hc
  by_cases h : a+b ≤ 1
  · rw [min_eq_right h]
    linarith
  · rw [min_eq_left (not_le.mp h).le,sub_self]
    exact measureReal_nonneg

theorem event_restrict_ae (μ : Measure Ω)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet s)
    (S : Set Ω) (hS : MeasurableSet S) (P : Ω → Prop) (hP : ∀ᵐ ω ∂μ, P ω) :
    ∃ E, MeasurableSet E ∧ μ.real E = μ.real S ∧ ∀ ω ∈ E, ω ∈ S ∧ P ω := by
  let bad := {ω | ¬P ω}
  have hb : μ bad = 0 := ae_iff.mp hP
  refine ⟨S\bad,hS.diff (complete bad hb),?_,?_⟩
  · apply measureReal_congr
    filter_upwards [hP] with ω hω
    simp only [mem_sdiff,mem_ofPred_eq,bad,not_not,hω,and_true]
  · intro ω hω
    exact ⟨hω.1,not_not.mp hω.2⟩

end
end MindFormal.A617Judgment
