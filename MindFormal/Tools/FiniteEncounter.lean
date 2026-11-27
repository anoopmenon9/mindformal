import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false

namespace MindFormal.FiniteEncounter
noncomputable section
open scoped BigOperators
open FiniteDecision
variable {S : Type*} [Fintype S]

def transition (P : S → S → ℝ) (f : S → ℝ) (s : S) : ℝ := ∑ t, P s t * f t

/-- The invariant equation is kept as an explicit condition on the whole
retained-state transition, not inferred from a constant encounter calendar. -/
def Invariant (π : S → ℝ) (P : S → S → ℝ) : Prop := ∀ t, ∑ s, π s * P s t = π t

theorem mean_transition (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ)
    (hπ : Invariant π P) : mean π (transition P f) = mean π f := by
  simp only [mean, transition, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Invariant] at *
  simp only [hπ]

/-- OM1.3/UO1.6: the exact change of a stationary conditional read is
current mark change plus changed continuation, with free-sampling mass paid.
Finite retained-state corner; the Poisson equation is the named missing
piece when a convergent centered series has not been constructed. -/
theorem conditional_response_poisson_finite_corner
    (π' : S → ℝ) (P P' : S → S → ℝ) (G G' w w' h : S → ℝ) (m : ℝ)
    (stationary : Invariant π' P')
    (poissonEquation : ∀ s, h s - transition P h s = G s - m * w s)
    (positiveFree : 0 < mean π' w') :
    mean π' G' / mean π' w' - m =
      mean π' (fun s ↦ G' s - G s - m * (w' s - w s) +
        (transition P' h s - transition P h s)) / mean π' w' := by
  have hpoint (s : S) : G' s - G s - m * (w' s - w s) +
      (transition P' h s - transition P h s) =
        G' s - m * w' s + (transition P' h s - h s) := by
    linarith [poissonEquation s]
  simp_rw [hpoint]
  have hid : mean π' (fun s ↦ G' s - m * w' s + (transition P' h s - h s)) =
      mean π' G' - m * mean π' w' := by
    have hi := mean_transition π' P' h stationary
    simp only [mean, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [mean] at hi
    rw [hi]
    have hm : (∑ s, π' s * (m * w' s)) = m * ∑ s, π' s * w' s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [hm]
    ring
  rw [hid]
  field_simp [ne_of_gt positiveFree]

end
end MindFormal.FiniteEncounter
