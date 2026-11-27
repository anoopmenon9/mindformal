import MindFormal.Chapters.Ch17.A686SharedComparison.HeldSearch
import MindFormal.Chapters.Ch17.A640SharedReports.OppositeStandards

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set A640SharedReports.HeldStandards

/-- Equal-utility priority is an instrument fixed before comparing modes.
The usual maximizer-support convention is maximum alone. -/
def priorityMaximum (u : Fin 2 → ℝ) (priority a : Fin 2) : Prop :=
  maximum u a ∧ (u 0 = u 1 → a = priority)

/-- P: RM1.18's exact two held searches: supports (8/5,1), requirements
(1/5,1/10), g=1/10, rate one, zero starts, release zero, deadline three,
all outputs eligible and fixed Fin priority. H: the utility table (including
any stipulated outcome probabilities used to compute it) is fixed before
comparing; this is the deterministic comparison, not a noisy-mean claim.
Steps: none. C: both FirstAt witnesses and the actual search events imply
that the decoded diffuse/focused acts are respectively 1/0. On those very
acts arbitrary utility membership is exactly U1≤U2 / U2≤U1, with both
strict opposite-only cases and the equal-utility compatible case. A declared
deterministic utility tie priority accepts only its matching winner; a deadline
earlier than both first hits completes neither act. Native finite use instead
requires its complete enclosure and error bill; no stationary law is inferred. -/
@[clause "19.27" 81]
theorem result_19_27_81_L687 (u : Fin 2 → ℝ) :
    ((∃ t ≤ 3, FirstAt (fun i t ↦ heldActivity 3 t i)
      A640Standards.HeldPool.Worked.exampleNeed t 1) ∧
     (∃ t ≤ 3, FirstAt (fun i t ↦ heldActivity (9 / 2) t i)
      A640Standards.HeldPool.Worked.exampleNeed t 0)) ∧
    ((heldSearch 3 3).event = some (Real.log (7 / 4), 1) ∧
     (heldSearch (9 / 2) 3).event = some (Real.log (23 / 5), 0) ∧
     heldChoice 3 3 = some 1 ∧ heldChoice (9 / 2) 3 = some 0 ∧
     heldAct 3 = 1 ∧ heldAct (9 / 2) = 0) ∧
    (maximum u (heldAct 3) ↔ u 0 ≤ u 1) ∧
    (maximum u (heldAct (9 / 2)) ↔ u 1 ≤ u 0) ∧
    (u 0 < u 1 → maximum u (heldAct 3) ∧ ¬maximum u (heldAct (9 / 2))) ∧
    (u 1 < u 0 → maximum u (heldAct (9 / 2)) ∧ ¬maximum u (heldAct 3)) ∧
    (u 0 = u 1 → maximum u (heldAct 3) ∧ maximum u (heldAct (9 / 2))) ∧
    (u 0 = u 1 → ∀ priority : Fin 2,
      (priorityMaximum u priority (heldAct 3) ↔ priority = 1) ∧
      (priorityMaximum u priority (heldAct (9 / 2)) ↔ priority = 0)) ∧
    (∀ H : ℝ, H < Real.log (7 / 4) → H < Real.log (23 / 5) →
      (heldSearch 3 H).event = none ∧ (heldSearch (9 / 2) H).event = none) := by
  have hd := held_binding.2.2.2.2.1
  have hf := held_binding.2.2.2.2.2
  have tests := A640SharedReports.HeldStandards.result_utility_19_27_81_L642 u
  refine ⟨held_firstAt, held_binding, ?_, ?_, ?_, ?_, ?_, ?_, held_early_deferral⟩
  · simpa only [hd] using tests.1
  · simpa only [hf] using tests.2.1
  · intro h
    rw [hd, hf, tests.1, tests.2.1]
    exact ⟨h.le, not_le.mpr h⟩
  · intro h
    rw [hd, hf, tests.1, tests.2.1]
    exact ⟨h.le, not_le.mpr h⟩
  · intro h
    rw [hd, hf, tests.1, tests.2.1]
    exact ⟨h.le, h.ge⟩
  · intro h priority
    rw [hd, hf]
    have huD := tests.1.mpr h.le
    have huF := tests.2.1.mpr h.ge
    simp only [priorityMaximum, huD, huF, true_and, h, true_implies, eq_comm]

end
end MindFormal.A686SharedComparison
