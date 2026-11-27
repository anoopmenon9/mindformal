import MindFormal.Tools.A630MenuSearch.Calibration
import MindFormal.Equations.AssembledDrift
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open scoped BigOperators

/-- The matched support is computed from the complete assembled input and
the entire remaining normalization pool. Signed unbounded relations,
current values, traces and actual native mode remain in these inputs. -/
theorem assembled_matched_classifier {N n : ℕ} {T Λ : Type*}
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (bar γ θ start U : ℝ) :
    let J := assembledInputs d u q s
    let P := d.activity.σ + ∑ j ∈ Finset.univ.erase i, J j
    0 < P ∧
      (bar ≤ U + γ * (θ * start + (1 - θ) *
          normalizedTarget d.activity.σ d.activity.g J i) ↔
        aspiration bar γ θ start (J i) P d.activity.g ≤ U) := by
  classical
  dsimp only
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin N))
    (assembledInputs d u q s) (Finset.mem_univ i)
  have hp : pool d.activity.σ (assembledInputs d u q s) =
      (d.activity.σ + ∑ j ∈ Finset.univ.erase i, assembledInputs d u q s j) +
        assembledInputs d u q s i := by
    unfold pool
    rw [← hsum]
    ring
  refine ⟨add_pos_of_pos_of_nonneg d.activity.σ_pos
    (Finset.sum_nonneg fun j _ ↦ d.transform.nonneg _), ?_⟩
  unfold normalizedTarget
  rw [hp]
  exact matched_classifier _ _ _ _ _ _ _ _

end
end MindFormal.A630MenuSearch
