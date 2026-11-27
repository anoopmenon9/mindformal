import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false

/-! External finite-game tests. Menus here are complete contingent policies,
with a dependent menu for each player; they are not pooled on-path acts. -/
namespace MindFormal.PolicyTests
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def nash {I : Type*} {D : I → Type*} [∀ i, Fintype (D i)]
    (played J : (i : I) → D i → ℝ) : Prop :=
  ∀ i, FiniteDecision.BestReply (played i) (J i)

theorem nash_iff_regret {I : Type*} {D : I → Type*}
    [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (played J : (i : I) → D i → ℝ)
    (hp : ∀ i, FiniteDecision.Probability (played i)) :
    nash played J ↔ ∀ i,
      Finset.univ.sup' Finset.univ_nonempty (J i) -
        FiniteDecision.mean (played i) (J i) = 0 := by
  exact forall_congr' fun i ↦ (FiniteDecision.zero_regret_iff _ _ (hp i)).symm

/-- `G` indexes exactly the genuine proper subgames of the declared game.
The continuation menus at each subgame may differ, as may the player menus. -/
def subgamePerfect {G I : Type*} {D : I → Type*} {C : G → I → Type*}
    [∀ i, Fintype (D i)] [∀ g i, Fintype (C g i)]
    (played J : (i : I) → D i → ℝ)
    (continuation payoff : (g : G) → (i : I) → C g i → ℝ) : Prop :=
  nash played J ∧ ∀ g, nash (continuation g) (payoff g)

theorem subgame_test {G I : Type*} {D : I → Type*} {C : G → I → Type*}
    [∀ i, Fintype (D i)] [∀ g i, Fintype (C g i)]
    (played J : (i : I) → D i → ℝ)
    (continuation payoff : (g : G) → (i : I) → C g i → ℝ) :
    subgamePerfect played J continuation payoff ↔
      (∀ i q, FiniteDecision.Probability q →
        FiniteDecision.mean q (J i) ≤ FiniteDecision.mean (played i) (J i)) ∧
      ∀ g i q, FiniteDecision.Probability q →
        FiniteDecision.mean q (payoff g i) ≤
          FiniteDecision.mean (continuation g i) (payoff g i) := Iff.rfl

theorem prediction_gain {D : Type*} (J prediction : D → ℝ) (b : D)
    {ε γ : ℝ} (herr : ∀ d, |prediction d - J d| ≤ ε)
    (hchoice : ∀ d, prediction d - prediction b ≤ γ) :
    ∀ d, J d - J b ≤ 2 * ε + γ := by
  intro d
  have hd := abs_le.mp (herr d)
  have hb := abs_le.mp (herr b)
  linarith [hchoice d]

theorem prediction_regret {D : Type*} [Fintype D] [Nonempty D]
    (J prediction played : D → ℝ) {ε γ : ℝ}
    (herr : ∀ d, |prediction d - J d| ≤ ε)
    (hchoice : ∀ d, prediction d - FiniteDecision.mean played prediction ≤ γ)
    (hp : FiniteDecision.Probability played) :
    Finset.univ.sup' Finset.univ_nonempty J - FiniteDecision.mean played J ≤
      2 * ε + γ := by
  have havg : FiniteDecision.mean played prediction -
      FiniteDecision.mean played J ≤ ε := by
    calc
      _ = ∑ d, played d * (prediction d - J d) := by
        simp [FiniteDecision.mean, mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ d, played d * ε := Finset.sum_le_sum fun d _ ↦
        mul_le_mul_of_nonneg_left (abs_le.mp (herr d)).2 (hp.1 d)
      _ = ε := by rw [← Finset.sum_mul, hp.2, one_mul]
  have hmax : Finset.univ.sup' Finset.univ_nonempty J ≤
      FiniteDecision.mean played J + (2 * ε + γ) := by
    apply (Finset.sup'_le_iff _ _).mpr
    intro d _
    have hd := (abs_le.mp (herr d)).1
    linarith [hchoice d]
  linarith

end
end MindFormal.PolicyTests
