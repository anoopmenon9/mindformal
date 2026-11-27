import MindFormal.Run.A641Practice.Pool
import MindFormal.Tools.A641Practice.QueryNeed
import MindFormal.Tools.A641Practice.QueryDerivative

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C]

def queryOtherPool (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (factors : Finset C) (outcome : C) : ℝ :=
  pool d.activity.σ (assembledInputs d u q s)-assembledInputs d u q s outcome-
    ∑ j ∈ factors, assembledInputs d u q s j

/-- The exact held-query balance conditions, applied to complete inputs.
The non-factor part of the outcome's entire raw row is zero. Equal
nonnegative links and cue activities are held comparison data. The
outcome's own transformed input is included in the full denominator. -/
structure CompleteQueryFrame (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (factors : Finset C) (outcome : C) (z w X : ℝ) : Prop where
  nonempty : factors.Nonempty
  distinct : outcome ∉ factors
  support_positive : 0 < z
  link_nonnegative : 0 ≤ w
  cue_nonnegative : 0 ≤ X
  relu : ∀ r, d.transform.ψ r=max r 0
  links : ∀ j ∈ factors, mindRelation s outcome j=w
  cues : ∀ j ∈ factors, mindActivity s j=X
  transformed : ∀ j ∈ factors, assembledInputs d u q s j=z
  other_raw : rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
    (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) outcome-
      (∑ j ∈ factors, mindRelation s outcome j*mindActivity s j)=0
structure CompleteQueryBalance (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (factors : Finset C) (outcome : C) (z w X : ℝ) : Prop
    extends CompleteQueryFrame d u q s factors outcome z w X where
  balance : ∀ j ∈ factors, mindActivity s j=
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j

namespace CompleteQueryFrame
variable {d : MindDriftData C n T Λ} {u q : C → ℝ} {s : MindState C n T Λ}
  {factors : Finset C} {outcome : C} {z w X : ℝ}
  (F : CompleteQueryFrame d u q s factors outcome z w X)
include F

theorem count_positive : 0 < (factors.card:ℝ) := by exact_mod_cast F.nonempty.card_pos

theorem other_pool_positive : 0 < queryOtherPool d u q s factors outcome := by
  classical
  have hs : (∑ j ∈ insert outcome factors, assembledInputs d u q s j) ≤
      ∑ j, assembledInputs d u q s j := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ ↦ d.transform.nonneg _)
  rw [Finset.sum_insert F.distinct] at hs
  unfold queryOtherPool pool
  linarith [d.activity.σ_pos]

theorem raw_row : rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
    (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) outcome=
      ((factors.card:ℝ)*w)*X := by
  have hc : (∑ j ∈ factors, mindRelation s outcome j*mindActivity s j)=
      ((factors.card:ℝ)*w)*X := by
    calc
      _ = ∑ j ∈ factors, w*X := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [F.links j hj,F.cues j hj]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  linarith only [F.other_raw,hc]

theorem outcome_input : assembledInputs d u q s outcome=((factors.card:ℝ)*w)*X := by
  change d.transform.ψ _ = _
  rw [F.raw_row,F.relu,max_eq_left]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) F.link_nonnegative) F.cue_nonnegative

theorem pool_eq : pool d.activity.σ (assembledInputs d u q s)=
    queryOtherPool d u q s factors outcome+(factors.card:ℝ)*z+((factors.card:ℝ)*w)*X := by
  have hc : (∑ j ∈ factors, assembledInputs d u q s j)=(factors.card:ℝ)*z := by
    calc
      _ = ∑ j ∈ factors, z := Finset.sum_congr rfl (fun j hj ↦ F.transformed j hj)
      _ = _ := by simp
  unfold queryOtherPool
  rw [hc,F.outcome_input]
  ring

end CompleteQueryFrame

namespace CompleteQueryBalance
variable {d : MindDriftData C n T Λ} {u q : C → ℝ} {s : MindState C n T Λ}
  {factors : Finset C} {outcome : C} {z w X : ℝ}
  (F : CompleteQueryBalance d u q s factors outcome z w X)
include F

theorem raw_fixed : ((factors.card:ℝ)*w)*X=
    ((factors.card:ℝ)*w)*max
      (z/(queryOtherPool d u q s factors outcome+(factors.card:ℝ)*z+
        ((factors.card:ℝ)*w)*X)-d.activity.g) 0 := by
  obtain ⟨j,hj⟩ := F.nonempty
  have hc := F.balance j hj
  rw [F.cues j hj] at hc
  change X=max (assembledInputs d u q s j/pool d.activity.σ (assembledInputs d u q s)-d.activity.g) 0 at hc
  rw [F.transformed j hj,F.toCompleteQueryFrame.pool_eq] at hc
  exact congrArg (fun x ↦ ((factors.card:ℝ)*w)*x) hc

/-- AS6.6's complete nonnegative root, including clipping and zero link. -/
theorem solved :
    let L := queryOtherPool d u q s factors outcome
    let U := L+(factors.card:ℝ)*z
    let a := (factors.card:ℝ)*w
    (d.activity.g*U < z → a*X=queryRaw U a d.activity.g z) ∧
    (z ≤ d.activity.g*U → a*X=0) ∧
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) outcome=
      max ((a*X)/(U+a*X)-d.activity.g) 0 ∧
    (w=0 → a*X=0) := by
  dsimp only
  have hU : 0 < queryOtherPool d u q s factors outcome+(factors.card:ℝ)*z :=
    add_pos F.toCompleteQueryFrame.other_pool_positive
      (mul_pos F.toCompleteQueryFrame.count_positive F.support_positive)
  have ha := mul_nonneg (Nat.cast_nonneg factors.card) F.link_nonnegative
  have hn := mul_nonneg ha F.cue_nonnegative
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hz
    exact query_fixed_unique hU ha d.activity.g_pos.le hz hn F.raw_fixed
  · intro hz
    exact query_clipped_fixed hU d.activity.g_pos.le hz hn F.raw_fixed
  · change max (assembledInputs d u q s outcome/pool d.activity.σ (assembledInputs d u q s)-d.activity.g) 0 = _
    rw [F.toCompleteQueryFrame.outcome_input,F.toCompleteQueryFrame.pool_eq]
  · intro hw
    rw [hw,mul_zero,zero_mul]

end CompleteQueryBalance
end
end MindFormal.A641Practice
