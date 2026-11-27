import MindFormal.Tools.A640Standards.SemanticBattery
import MindFormal.Tools.A640Standards.MarkError

set_option linter.style.header false

namespace MindFormal.A640Standards.MenuGames
noncomputable section
open FiniteDecision
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type*} [Fintype A] {C : A → Type*} [∀ i, Fintype (C i)]

/-- Player menus are allowed to differ. Their joint law is a law on the
dependent product of the declared menus, not an enlarged dummy game. -/
structure Law (A : Type*) [Fintype A] (C : A → Type*) [∀ i, Fintype (C i)] where
  joint : ((i : A) → C i) → ℝ
  probability : Probability joint

namespace Law
variable (S : Law A C)

def marginal (i : A) : C i → ℝ := MarkError.push S.joint (fun s ↦ s i)

theorem marginal_probability (i : A) : Probability (S.marginal i) :=
  MarkError.push_probability S.joint (fun s ↦ s i) S.probability

def Product : Prop := ∀ s, S.joint s=∏ i, S.marginal i (s i)

abbrev Opponents (i : A) := (j : {j : A // j ≠ i}) → C j

def insert (i : A) (a : C i) (s : Opponents (C := C) i) : (j : A) → C j :=
  fun j ↦ if h : j=i then h.symm ▸ a else s ⟨j,h⟩

def payoff (u : A → ((i : A) → C i) → ℝ) (i : A) (a : C i) : ℝ :=
  ∑ s : Opponents (C := C) i,
    (∏ j : {j : A // j ≠ i}, S.marginal j.val (s j))*u i (insert i a s)

def Nash (u : A → ((i : A) → C i) → ℝ) : Prop :=
  S.Product ∧ ∀ i, BestReply (S.marginal i) (S.payoff u i)

theorem nash_iff [∀ i, Nonempty (C i)] (u : A → ((i : A) → C i) → ℝ) :
    S.Nash u ↔ S.Product ∧ ∀ i,
      Finset.univ.sup' Finset.univ_nonempty (S.payoff u i)-
        mean (S.marginal i) (S.payoff u i)=0 := by
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  exact (zero_regret_iff _ _ (S.marginal_probability i)).symm

theorem nash_support_iff (u : A → ((i : A) → C i) → ℝ) :
    S.Nash u ↔ S.Product ∧ ∀ i a, 0 < S.marginal i a →
      ∀ b, S.payoff u i b ≤ S.payoff u i a := by
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦
    bestReply_support_iff _ _ (S.marginal_probability i)

def gain (u : A → ((i : A) → C i) → ℝ) (i : A) (a b : C i) : ℝ :=
  ∑ s, if s i=a then S.joint s*(u i s-u i (Function.update s i b)) else 0

theorem gain_self (u : A → ((i : A) → C i) → ℝ) (i : A) (a : C i) :
    S.gain u i a a=0 := by
  apply Finset.sum_eq_zero
  intro s _
  split_ifs with hs
  · rw [← hs,Function.update_eq_self]
    simp
  · rfl

def Correlated (u : A → ((i : A) → C i) → ℝ) : Prop :=
  ∀ i a b, 0 ≤ S.gain u i a b

/-- All nonnegative recommendation-dependent randomized bills are tested.
Probability-valued rows are included, as are deterministic deviations. -/
theorem correlated_iff (u : A → ((i : A) → C i) → ℝ) :
    S.Correlated u ↔ ∀ i (q : C i → C i → ℝ), (∀ a b, 0 ≤ q a b) →
      0 ≤ ∑ a, ∑ b, q a b*S.gain u i a b := by
  constructor
  · intro h i q hq
    exact Finset.sum_nonneg (fun a _ ↦ Finset.sum_nonneg
      (fun b _ ↦ mul_nonneg (hq a b) (h i a b)))
  · intro h i a b
    simpa using h i (fun c d ↦ if c=a then (if d=b then 1 else 0) else 0)
      (by intro c d; split_ifs <;> norm_num)

theorem contrast_nash (u : A → ((i : A) → C i) → ℝ)
    (learned : (i : A) → C i → ℝ) (product : S.Product)
    (contrasts : ∀ i a b, learned i a - learned i b = S.payoff u i a - S.payoff u i b)
    (selects : ∀ i a, 0 < S.marginal i a → ∀ b, learned i b ≤ learned i a) :
    S.Nash u :=
  ⟨product,fun i ↦ bestReply_of_contrasts _ _ _ (S.marginal_probability i)
    (contrasts i) (selects i)⟩

end Law
end
end MindFormal.A640Standards.MenuGames
