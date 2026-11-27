import MindTag
import MindFormal.Run.A641Awareness.Signs

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J)

/-- P: the given complete coupled history, viewed through its observed
continuation, with every member's original dimensions and own pool.
H: any time and member-specific awareness bars. C: AS1.7's exact incidence
sign set and the full member target; no cross-member normalization. -/
@[clause "23.6" 28]
theorem result_23_6_28_L645 (bar : A → ℝ) (t : ℝ≥0) (ω : Ω) :
    incidence r bar t ω={p | 0 ≤ margin r bar t ω p} ∧
    ∀ a i, target r a t ω i=normalizedTarget (r.member a).activity.σ
      (r.member a).activity.g
      (assembledInputs (r.member a).drift (r.input t ω a) (r.rawMode t ω a)
        (r.path a t ω)) i := incidence_sign r bar t ω

/-- P: the same complete native group. H: a nonempty finite member set
and the declared calibrated alignment at this time. C: simultaneous
membership is exactly the minimum of the current margins, AS1.8. -/
@[clause "23.6" 29]
theorem result_23_6_29_L645 [Nonempty A] (bar : A → ℝ) (t : ℝ≥0) (ω : Ω)
    (χ : (a : A) → Fin (N a)) :
    (0 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ margin r bar t ω ⟨a,χ a⟩)) ↔
      ∀ a, (⟨a,χ a⟩ : (a : A) × Fin (N a)) ∈ incidence r bar t ω :=
  aligned_all r bar t ω χ

/-- P: the same complete native group. H: a nonempty finite member set
and the declared calibrated alignment at this time. C: any-member
membership is exactly the maximum of the current margins, AS1.8. -/
@[clause "23.6" 30]
theorem result_23_6_30_L645 [Nonempty A] (bar : A → ℝ) (t : ℝ≥0) (ω : Ω)
    (χ : (a : A) → Fin (N a)) :
    (0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ margin r bar t ω ⟨a,χ a⟩)) ↔
      ∃ a, (⟨a,χ a⟩ : (a : A) × Fin (N a)) ∈ incidence r bar t ω :=
  aligned_any r bar t ω χ

end
end MindFormal.A641Awareness
