import MindFormal.Tools.A630EncounterLaws.GaussianRegret
import MindFormal.Tools.A630EncounterLaws.Separation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open FiniteDecision A640Standards A640Standards.MenuGames
open scoped BigOperators NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type*} [Fintype A] [Nonempty A]
  {C : A → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] [∀ i, LinearOrder (C i)]

def noiseBill (S : Law A C) (u : A → ((i : A) → C i) → ℝ)
    (learned : (i : A) → C i → ℝ) (σ : A → ℝ≥0) (i : A) : ℝ :=
  2*fit (learned i) (S.payoff u i)+(σ i:ℝ)*Real.sqrt (2*Real.log (Fintype.card (C i)))

/-- Missing and off-menu acts remain actual outcomes in the distance
certificate. An exact game law is embedded by Some in every coordinate. -/
def menuEmbed (s : (i : A) → C i) : (i : A) → Option (C i) := fun i ↦ some (s i)

theorem gaussian_nash_certificate (S : Law A C) (u : A → ((i : A) → C i) → ℝ)
    (learned : (i : A) → C i → ℝ) (σ : A → ℝ≥0) (positive : ∀ i, 0 < σ i)
    (response : ∀ i, S.marginal i=Quantal.response (gaussianErrors (σ i)) (learned i))
    (raw : ((i : A) → Option (C i)) → ℝ) {ε εR : ℝ}
    (error : MarkError.tv raw (MarkError.push S.productJoint menuEmbed) ≤ εR)
    (separation : ENNReal.ofReal (upper (noiseBill S u learned σ)) <
      Law.regretModulus u (ε-εR)) :
    ∃ Q : Law A C, Q.Nash u ∧
      MarkError.tv raw (MarkError.push Q.joint menuEmbed) < ε := by
  have regret : S.maxRegret u ≤ upper (noiseBill S u learned σ) := by
    apply Finset.sup'_le
    intro i _
    have hr := gaussian_regret (learned i) (S.payoff u i) (positive i)
    rw [← response i] at hr
    exact hr.trans (le_upper (noiseBill S u learned σ) i)
  obtain ⟨Q,hQ,hd⟩ := S.below_modulus u (ε-εR)
    ((ENNReal.ofReal_le_ofReal regret).trans_lt separation)
  refine ⟨Q,hQ,?_⟩
  have ht := MarkError.tv_triangle raw (MarkError.push S.productJoint menuEmbed)
    (MarkError.push Q.joint menuEmbed)
  have hc := MarkError.push_contraction S.productJoint Q.joint menuEmbed
  linarith

end
end MindFormal.A630EncounterLaws
