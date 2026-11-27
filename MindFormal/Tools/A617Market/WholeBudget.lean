import MindFormal.Tools.MarketComparisonMath.Welfare

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A617Market
noncomputable section
open Set
open scoped BigOperators
variable {C : Type*} [Fintype C]
attribute [local instance] Classical.decEq

def linearJudgment (w z : C → ℝ) : ℝ := ∑ j, w j*z j

def unitBundle (i : C) : C → ℝ := fun j ↦ if j=i then 1 else 0

theorem linearJudgment_unit (w : C → ℝ) (i : C) :
    linearJudgment w (unitBundle i)=w i := by simp [linearJudgment,unitBundle]

def wholeBudgetMaximum (w p : C → ℝ) (i : C) : Prop :=
  ∀ z : C → ℝ, (∀ j, 0 ≤ z j) → linearJudgment p z ≤ p i →
    linearJudgment w z ≤ w i

/-- W1.3 uses every nonnegative affordable bundle, including fractional
substitutions. Testing the original finite menu would not prove this. -/
theorem wholeBudget_iff (w p : C → ℝ) (i : C) (hp : ∀ j, 0 < p j)
    (hwi : 0 ≤ w i) :
    wholeBudgetMaximum w p i ↔ ∀ j, 0 ≤ w i-(p i/p j)*w j := by
  constructor
  · intro h j
    let z : C → ℝ := fun k ↦ if k=j then p i/p j else 0
    have hz : ∀ k, 0 ≤ z k := by
      intro k
      dsimp [z]
      split_ifs
      · exact div_nonneg (hp i).le (hp j).le
      · exact le_rfl
    have hc : linearJudgment p z=p i := by
      simp only [linearJudgment,z,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      field_simp [(hp j).ne']
    have hv := h z hz hc.le
    have hj : linearJudgment w z=w j*(p i/p j) := by simp [linearJudgment,z]
    rw [hj] at hv
    linarith
  · intro h z hz hb
    have hcoef j : w j ≤ (w i/p i)*p j := by
      have hh := h j
      have hj := hp j
      have hi := hp i
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hi).mpr
      have hdiv := sub_nonneg.mp hh
      rw [div_mul_eq_mul_div] at hdiv
      have hm := (div_le_iff₀ hj).mp hdiv
      nlinarith
    calc
      linearJudgment w z ≤ ∑ j, ((w i/p i)*p j)*z j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcoef j) (hz j)
      _ = (w i/p i)*linearJudgment p z := by simp only [linearJudgment,mul_assoc,Finset.mul_sum]
      _ ≤ (w i/p i)*p i := mul_le_mul_of_nonneg_left hb (div_nonneg hwi (hp i).le)
      _ = w i := div_mul_cancel₀ _ (hp i).ne'

/-- Equal prices support the owned unit in the complete continuous budget
as soon as its positive weight dominates every other weight. -/
theorem equal_price_support (w : C → ℝ) (i : C) (hwi : 0 ≤ w i)
    (hw : ∀ j, w j ≤ w i) : wholeBudgetMaximum w (fun _ ↦ 1) i := by
  apply (wholeBudget_iff w _ i (fun _ ↦ by norm_num) hwi).mpr
  intro j
  simpa using sub_nonneg.mpr (hw j)

def linearOrder (w : C → ℝ) : MarketComparisonMath.JudgingOrder (C → ℝ) where
  weak z y := linearJudgment w y ≤ linearJudgment w z
  complete _ _ := le_total _ _
  transitive h h' := h'.trans h

/-- A feasible permutation is a simultaneous strict Pareto improvement
when each person's actual endpoint weight gives its destination the edge. -/
theorem cycle_pareto (w : C → C → ℝ) (σ : Equiv.Perm C)
    (h : ∀ i, w i i < w i (σ i)) :
    (∀ g, (∑ i, unitBundle (σ i) g)=∑ i, unitBundle i g) ∧
      (∀ i, (linearOrder (w i)).strict (unitBundle (σ i)) (unitBundle i)) := by
  constructor
  · intro g
    exact Equiv.sum_comp σ (fun i ↦ unitBundle i g)
  · intro i
    change linearJudgment (w i) (unitBundle i) ≤ linearJudgment (w i) (unitBundle (σ i)) ∧
      ¬linearJudgment (w i) (unitBundle (σ i)) ≤ linearJudgment (w i) (unitBundle i)
    rw [linearJudgment_unit,linearJudgment_unit]
    exact ⟨(h i).le,not_le.mpr (h i)⟩

def nonnegativeBundles : Set (C → ℝ) := {z | ∀ g, 0 ≤ z g}

def permutationAllocation (σ : Equiv.Perm C) :
    MarketComparisonMath.ResourceAllocation (fun _ : C ↦ nonnegativeBundles)
      (fun i ↦ unitBundle i) where
  bundle i := unitBundle (σ i)
  domain i g := by dsimp [unitBundle]; split_ifs <;> norm_num
  feasible g := (Equiv.sum_comp σ (fun i ↦ unitBundle i g)).le

theorem cycle_excludes_prices [Nonempty C] (w : C → C → ℝ) (σ : Equiv.Perm C)
    (h : ∀ i, w i i < w i (σ i)) :
    MarketComparisonMath.ParetoImprovement (fun _ ↦ nonnegativeBundles)
      (fun i ↦ unitBundle i) (fun i ↦ linearOrder (w i))
        (permutationAllocation (Equiv.refl C)) (permutationAllocation σ) ∧
    (∀ p : MarketComparisonMath.ResourcePrices C,
      ¬MarketComparisonMath.PriceCertificate (fun _ ↦ nonnegativeBundles)
        (fun i ↦ unitBundle i) p (fun i ↦ linearOrder (w i))
          (permutationAllocation (Equiv.refl C))) := by
  have hstrict := (cycle_pareto w σ h).2
  have hi : MarketComparisonMath.ParetoImprovement (fun _ ↦ nonnegativeBundles)
      (fun i ↦ unitBundle i) (fun i ↦ linearOrder (w i))
        (permutationAllocation (Equiv.refl C)) (permutationAllocation σ) :=
    ⟨fun i ↦ (hstrict i).1,⟨Classical.arbitrary C,hstrict _⟩⟩
  refine ⟨hi,fun p hp ↦ ?_⟩
  exact MarketComparisonMath.price_excludes_pareto _ _ p _ _ hp ⟨_,hi⟩

end
end MindFormal.A617Market
