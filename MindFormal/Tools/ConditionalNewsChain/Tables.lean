import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic
set_option linter.style.header false

/-! Finite joint information, with zero cells kept separate from conditional
probabilities. No equality of outcome prevalences or conditional independence
of the two observations is imposed. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open scoped BigOperators
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

structure JointTable (A B I : Type*) [Fintype A] [Fintype B] [Fintype I] where
  mass : A → B → I → ℝ
  nonneg : ∀ a b i, 0 ≤ mass a b i
  total : ∑ a, ∑ b, ∑ i, mass a b i = 1

namespace JointTable
variable (Q : JointTable A B I)

def oldMass (a : A) (i : I) : ℝ := ∑ b, Q.mass a b i
def oldFrequency (a : A) : ℝ := ∑ i, Q.oldMass a i
def cell (a : A) (b : B) : ℝ := ∑ i, Q.mass a b i
def latestMass (b : B) (i : I) : ℝ := ∑ a, Q.mass a b i
def latestFrequency (b : B) : ℝ := ∑ i, Q.latestMass b i
def marginal (i : I) : ℝ := ∑ b, Q.latestMass b i
def prior (a : A) (i : I) : ℝ := Q.oldMass a i / Q.oldFrequency a
def posterior (a : A) (b : B) (i : I) : ℝ := Q.mass a b i / Q.cell a b
def latest (b : B) (i : I) : ℝ := Q.latestMass b i / Q.latestFrequency b
def likelihood (a : A) (b : B) (i : I) : ℝ := Q.mass a b i / Q.oldMass a i

def LatestSufficient : Prop :=
  ∀ a b, 0 < Q.cell a b → ∀ i, Q.posterior a b i = Q.latest b i

theorem oldMass_nonneg (a : A) (i : I) : 0 ≤ Q.oldMass a i :=
  Finset.sum_nonneg fun b _ ↦ Q.nonneg a b i

theorem mass_le_oldMass (a : A) (b : B) (i : I) : Q.mass a b i ≤ Q.oldMass a i :=
  Finset.single_le_sum (fun c _ ↦ Q.nonneg a c i) (Finset.mem_univ b)

theorem oldFrequency_nonneg (a : A) : 0 ≤ Q.oldFrequency a :=
  Finset.sum_nonneg fun i _ ↦ Q.oldMass_nonneg a i

theorem cell_le_oldFrequency (a : A) (b : B) : Q.cell a b ≤ Q.oldFrequency a :=
  Finset.sum_le_sum fun i _ ↦ Q.mass_le_oldMass a b i

theorem latestMass_nonneg (b : B) (i : I) : 0 ≤ Q.latestMass b i :=
  Finset.sum_nonneg fun a _ ↦ Q.nonneg a b i

theorem latestMass_le_frequency (b : B) (i : I) :
    Q.latestMass b i ≤ Q.latestFrequency b :=
  Finset.single_le_sum (fun k _ ↦ Q.latestMass_nonneg b k) (Finset.mem_univ i)

theorem cell_le_latestFrequency (a : A) (b : B) : Q.cell a b ≤ Q.latestFrequency b := by
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (fun c _ ↦ Q.nonneg c b i) (Finset.mem_univ a)

theorem product_identity (a : A) (b : B) (i : I) :
    Q.prior a i * Q.likelihood a b i = Q.mass a b i / Q.oldFrequency a := by
  by_cases h : Q.oldMass a i = 0
  · have hz : Q.mass a b i = 0 := le_antisymm
      (by simpa only [h] using Q.mass_le_oldMass a b i) (Q.nonneg a b i)
    simp [prior, likelihood, h, hz]
  · unfold prior likelihood
    field_simp

theorem normalizer_identity (a : A) (b : B) :
    (∑ i, Q.prior a i * Q.likelihood a b i) = Q.cell a b / Q.oldFrequency a := by
  simp_rw [Q.product_identity a b]
  rw [← Finset.sum_div]
  rfl

/-- Bayes' normalized expression is derived, including outcome cells whose
old mass vanishes. Only the observed joint cell must have positive mass. -/
theorem bayes (a : A) (b : B) (hab : 0 < Q.cell a b) (i : I) :
    Q.posterior a b i = Q.prior a i * Q.likelihood a b i /
      (∑ k, Q.prior a k * Q.likelihood a b k) := by
  have ha : 0 < Q.oldFrequency a := lt_of_lt_of_le hab (Q.cell_le_oldFrequency a b)
  rw [Q.product_identity, Q.normalizer_identity]
  unfold posterior
  field_simp

theorem total_probability (i : I) :
    Q.marginal i = ∑ b, Q.latestFrequency b * Q.latest b i := by
  unfold marginal
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : Q.latestFrequency b = 0
  · have hz : Q.latestMass b i = 0 := le_antisymm
      (by simpa only [h] using Q.latestMass_le_frequency b i) (Q.latestMass_nonneg b i)
    simp [latest, h, hz]
  · unfold latest
    field_simp

theorem latest_sum (b : B) (hb : 0 < Q.latestFrequency b) : ∑ i, Q.latest b i = 1 := by
  simp only [latest, ← Finset.sum_div]
  exact div_self hb.ne'

theorem frequencies_sum : ∑ b, Q.latestFrequency b = 1 := by
  unfold latestFrequency latestMass
  calc
    (∑ b, ∑ i, ∑ a, Q.mass a b i) = ∑ b, ∑ a, ∑ i, Q.mass a b i := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ i, Q.mass a b i := Finset.sum_comm
    _ = 1 := Q.total

theorem sufficient_reduction (h : Q.LatestSufficient) (a : A) (b : B)
    (hab : 0 < Q.cell a b) (i : I) :
    Q.posterior a b i = Q.latest b i ∧
      Q.prior a i * Q.likelihood a b i /
        (∑ k, Q.prior a k * Q.likelihood a b k) = Q.latest b i ∧
      Q.marginal i = ∑ c, Q.latestFrequency c * Q.latest c i :=
  ⟨h a b hab i, (Q.bayes a b hab i).symm.trans (h a b hab i), Q.total_probability i⟩

end JointTable
end
end MindFormal.ConditionalNewsChain
