import MindFormal.Tools.A640Standards.MenuGames

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open FiniteDecision MenuGames
open scoped BigOperators ENNReal
attribute [local instance] Classical.decEq

/-- A strict true gap defeats both the comparison loss and its contrast
error on each successful history. -/
theorem strict_gap_choice {C : Type*} (chosen best : C) (actual learned : C → ℝ)
    {ε γ : ℝ}
    (loss : ∀ d, learned d - learned chosen ≤ ε)
    (contrast : ∀ a b, |(learned a - learned b) - (actual a - actual b)| ≤ γ)
    (gap : ∀ d, d ≠ best → ε + γ < actual best - actual d) : chosen=best := by
  by_contra hn
  have hc := (abs_le.mp (contrast best chosen)).1
  linarith [loss best,gap chosen hn]

/-- The two finite maxima price different physical sources of error. -/
theorem maximum_contrast_bill {D S : Type*} [Fintype D] [Nonempty D] [Fintype S]
    (target error : S → ℝ) (U : D → S → ℝ) (route learned : D → ℝ)
    (pair : ∀ a b,
      |(learned a - learned b) - ((∑ s, target s * U a s) - (∑ s, target s * U b s))| ≤
        (∑ s, error s * |U a s - U b s|) + |route a - route b|) (a b : D) :
    |(learned a-learned b)-((∑ s, target s*U a s)-(∑ s, target s*U b s))| ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun d : D×D ↦ ∑ s, error s*|U d.1 s-U d.2 s|)+
      Finset.univ.sup' Finset.univ_nonempty (fun d : D×D ↦ |route d.1-route d.2|) := by
  exact (pair a b).trans (add_le_add
    (Finset.le_sup' (fun d : D×D ↦ ∑ s,error s*|U d.1 s-U d.2 s|)
      (Finset.mem_univ (a,b)))
    (Finset.le_sup' (fun d : D×D ↦ |route d.1-route d.2|) (Finset.mem_univ (a,b))))

namespace MenuGames.Law
variable {A : Type*} [Fintype A] [Nonempty A] {C : A → Type*}
  [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

def productJoint (S : Law A C) (s : (i : A) → C i) : ℝ := ∏ i,S.marginal i (s i)

def maxRegret (S : Law A C) (u : A → ((i : A) → C i) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦
    Finset.univ.sup' Finset.univ_nonempty (S.payoff u i)-mean (S.marginal i) (S.payoff u i))

def nearNash (S : Law A C) (u : A → ((i : A) → C i) → ℝ) (h : ℝ) : Prop :=
  ∃ Q : Law A C,Q.Nash u ∧ MarkError.tv S.productJoint Q.joint < h

/-- The game-specific modulus is constructed from that game's complete
payoff table and Nash set. Infinity covers an empty outside set. -/
def regretModulus (u : A → ((i : A) → C i) → ℝ) (h : ℝ) : ℝ≥0∞ :=
  ⨅ S : Law A C,⨅ (_ : ¬ S.nearNash u h),ENNReal.ofReal (S.maxRegret u)

theorem below_modulus (S : Law A C) (u : A → ((i : A) → C i) → ℝ) (h : ℝ)
    (small : ENNReal.ofReal (S.maxRegret u) < regretModulus u h) : S.nearNash u h := by
  by_contra hn
  have he : regretModulus u h ≤ ENNReal.ofReal (S.maxRegret u) :=
    (iInf_le _ S).trans (iInf_le _ hn)
  exact (not_lt_of_ge he) small

theorem distance_bill (S : Law A C) (u : A → ((i : A) → C i) → ℝ)
    (raw : ((i : A) → C i) → ℝ) {missing dependence h : ℝ}
    (hm : MarkError.tv raw S.joint ≤ missing)
    (hd : MarkError.tv S.joint S.productJoint ≤ dependence)
    (small : ENNReal.ofReal (S.maxRegret u) < regretModulus u h) :
    ∃ Q : Law A C,Q.Nash u ∧ MarkError.tv raw Q.joint < missing+dependence+h := by
  obtain ⟨Q,hQ,hq⟩ := S.below_modulus u h small
  refine ⟨Q,hQ,?_⟩
  have hb := MarkError.tv_triangle raw S.joint Q.joint
  have hc := MarkError.tv_triangle S.joint S.productJoint Q.joint
  linarith

end MenuGames.Law
end
end MindFormal.A640Standards
