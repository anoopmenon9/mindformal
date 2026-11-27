import MindFormal.Tools.GroupsWorld.StateLocalization
import MindFormal.Tools.GroupsWorld.FiniteStateBrackets
set_option linter.style.header false

/-! Stopping preserves pathwise continuous finite variation, including
its singular part, with no bound on the random total variation. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

theorem monotone_untopA_min (r : WithTop ℝ≥0) :
    Monotone fun s : ℝ≥0 ↦ (min (s : WithTop ℝ≥0) r).untopA := by
  induction r using WithTop.recTopCoe with
  | top =>
    have he : (fun s : ℝ≥0 ↦ (min (s : WithTop ℝ≥0) ⊤).untopA) = id :=
      funext fun s ↦ by rw [min_top_right]; rfl
    rw [he]
    exact monotone_id
  | coe r =>
    have he : (fun s : ℝ≥0 ↦ (min (s : WithTop ℝ≥0) r).untopA) = fun s ↦ min s r :=
      funext fun s ↦ by rw [← WithTop.coe_min]; rfl
    rw [he]
    exact monotone_id.min monotone_const

theorem boundedVariationOn_stopped {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω)
    (hv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T)) :
    BoundedVariationOn (fun s ↦ stoppedProcess A τ s ω) (Icc 0 T) := by
  apply ne_top_of_le_ne_top hv
  change eVariationOn ((fun s ↦ A s ω) ∘
    (fun s : ℝ≥0 ↦ (min (s : WithTop ℝ≥0) (τ ω)).untopA)) (Icc 0 T) ≤ _
  apply eVariationOn.comp_le_of_monotoneOn (fun s ↦ A s ω)
    (fun s : ℝ≥0 ↦ (min (s : WithTop ℝ≥0) (τ ω)).untopA)
    ((monotone_untopA_min (τ ω)).monotoneOn _)
  intro s hs
  exact ⟨bot_le, (WithTop.untopA_le (min_le_left (s : WithTop ℝ≥0) (τ ω))).trans hs.2⟩

theorem continuous_stopped_path {Ω G : Type*} [TopologicalSpace G]
    (A : ℝ≥0 → Ω → G) (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hc : Continuous fun s ↦ A s ω) :
    Continuous fun s ↦ stoppedProcess A τ s ω := by
  convert hc.comp (continuous_untopA_min (τ ω)) using 1
  funext s
  rfl

end
end MindFormal.GroupsWorld
