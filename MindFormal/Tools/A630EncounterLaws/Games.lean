import MindFormal.Tools.A640Standards.NashModulus
import MindFormal.Tools.QuantalIdentification

set_option linter.style.header false

namespace MindFormal.A630EncounterLaws
noncomputable section
open FiniteDecision A640Standards.MenuGames
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type*} [Fintype A] {C : A → Type*} [∀ i, Fintype (C i)]

/-- The response family is declared in advance on each player's own menu.
It need not be Gaussian, logit, continuous, unique, or independent of a
fixed external scale. Product play remains a separate requirement. -/
def Quantal (S : Law A C) (u : A → ((i : A) → C i) → ℝ)
    (Q : (i : A) → (C i → ℝ) → (C i → ℝ)) : Prop :=
  S.Product ∧ ∀ i, S.marginal i = Q i (S.payoff u i)

theorem quantal_iff (S : Law A C) (u : A → ((i : A) → C i) → ℝ)
    (Q : (i : A) → (C i → ℝ) → (C i → ℝ)) :
    Quantal S u Q ↔ S.Product ∧ ∀ i a, S.marginal i a = Q i (S.payoff u i) a := by
  simp only [Quantal, funext_iff]

/-- Every deterministic recommendation map on the same dependent joint
menu is tested. The diagonal self-deviation is proved zero from payoffs. -/
theorem obedience_iff (S : Law A C) (u : A → ((i : A) → C i) → ℝ) :
    S.Correlated u ↔ ∀ i (deviate : C i → C i),
      0 ≤ ∑ a, S.gain u i a (deviate a) := by
  constructor
  · intro h i d
    exact Finset.sum_nonneg fun a _ ↦ h i a (d a)
  · intro h i
    exact (FiniteDecision.obedience_iff (S.gain u i) (S.gain_self u i)).mpr (h i)

end
end MindFormal.A630EncounterLaws
