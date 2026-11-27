import MindFormal.Run.GivenCompleteHistory.Read
import MindFormal.Tools.AwareSets

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

variable (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J)

def margin (bar : A → ℝ) (t : ℝ≥0) (ω : Ω) (p : (a : A) × Fin (N a)) : ℝ :=
  activity r p.1 t ω p.2-bar p.1

def incidence (bar : A → ℝ) (t : ℝ≥0) (ω : Ω) : Set ((a : A) × Fin (N a)) :=
  {p | bar p.1 ≤ activity r p.1 t ω p.2}

/-- A complete group's incidence set is read member by member. Its own
actual transformed support, rather than another member's pool, determines
each target. This applies in particular to every complete native experiment. -/
theorem incidence_sign (bar : A → ℝ) (t : ℝ≥0) (ω : Ω) :
    incidence r bar t ω={p | 0 ≤ margin r bar t ω p} ∧
    ∀ a i, target r a t ω i=normalizedTarget (r.member a).activity.σ
      (r.member a).activity.g
      (assembledInputs (r.member a).drift (r.input t ω a) (r.rawMode t ω a)
        (r.path a t ω)) i := by
  refine ⟨?_,fun _ _ ↦ rfl⟩
  ext p
  change bar p.1 ≤ activity r p.1 t ω p.2 ↔
    0 ≤ activity r p.1 t ω p.2-bar p.1
  exact sub_nonneg.symm

theorem aligned_all [Nonempty A] (bar : A → ℝ) (t : ℝ≥0) (ω : Ω)
    (χ : (a : A) → Fin (N a)) :
    (0 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ margin r bar t ω ⟨a,χ a⟩)) ↔
      ∀ a, (⟨a,χ a⟩ : (a : A) × Fin (N a)) ∈ incidence r bar t ω := by
  simpa only [incidence,margin,Set.mem_ofPred_eq,sub_nonneg] using
    (aligned_awareness (fun a ↦ margin r bar t ω ⟨a,χ a⟩)).1

theorem aligned_any [Nonempty A] (bar : A → ℝ) (t : ℝ≥0) (ω : Ω)
    (χ : (a : A) → Fin (N a)) :
    (0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ margin r bar t ω ⟨a,χ a⟩)) ↔
      ∃ a, (⟨a,χ a⟩ : (a : A) × Fin (N a)) ∈ incidence r bar t ω := by
  simpa only [incidence,margin,Set.mem_ofPred_eq,sub_nonneg] using
    (aligned_awareness (fun a ↦ margin r bar t ω ⟨a,χ a⟩)).2

end
end MindFormal.A641Awareness
