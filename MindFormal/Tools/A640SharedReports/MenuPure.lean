import MindFormal.Tools.A640Standards.MenuGames

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.MenuPure
noncomputable section
open Set A640Standards A640Standards.MenuGames FiniteDecision
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type*} [Fintype A] {C : A → Type*} [∀ i,Fintype (C i)]

def point {X : Type*} (a x:X) : ℝ := if x=a then 1 else 0

def law (a:(i:A)→C i) : Law A C where
  joint := point a
  probability := by
    constructor
    · intro s;unfold point;split_ifs <;> norm_num
    · rw [Finset.sum_eq_single a]
      · simp [point]
      · intro b _ hba;simp [point,hba]
      · simp

omit [∀ i,Fintype (C i)] in
theorem point_product (a s:(i:A)→C i) : point a s=∏ i,point (a i) (s i) := by
  by_cases he:s=a
  · subst s;simp [point]
  · obtain ⟨j,hj⟩ : ∃ j,s j≠a j := by
      by_contra h
      exact he (funext (fun j ↦ by simpa using not_exists.mp h j))
    rw [point,ite_eq_right he,Finset.prod_eq_zero (Finset.mem_univ j)]
    simp [point,hj]

theorem marginal (a:(i:A)→C i) (i:A) : (law a).marginal i=point (a i) := by
  funext d
  unfold Law.marginal MarkError.push
  rw [Finset.sum_eq_single a]
  · simp [law,point,eq_comm]
  · intro m _ hma
    simp [law,point,hma]
  · simp

theorem product (a:(i:A)→C i) : (law a).Product := by
  intro s
  change point a s=∏ i,(law a).marginal i (s i)
  simp only [marginal]
  exact point_product a s

theorem payoff (a:(i:A)→C i) (u:A→((i:A)→C i)→ℝ) (i:A) (d:C i) :
    (law a).payoff u i d=u i (Function.update a i d) := by
  simp only [Law.payoff,marginal]
  have he (s:Law.Opponents (C:=C) i) :
      (∏ j:{j:A//j≠i},point (a j.val) (s j))=point (fun j:{j:A//j≠i} ↦ a j.val) s :=
    (point_product _ _).symm
  simp_rw [he]
  simp only [point,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1

theorem nash_iff (a:(i:A)→C i) (u:A→((i:A)→C i)→ℝ) :
    (law a).Nash u ↔ ∀ i (d:C i),u i (Function.update a i d)≤u i a := by
  rw [Law.nash_support_iff]
  simp only [product,true_and,marginal,point]
  constructor
  · intro h i d
    have hh := h i (a i) (by simp) d
    simpa only [payoff,Function.update_eq_self] using hh
  · intro h i d hd b
    have he:d=a i := by by_contra hn;simp [hn] at hd
    subst d
    simpa only [payoff,Function.update_eq_self] using h i b

/-- A product of actual per-player winner cells, with the pure equilibrium
condition computed by every deviation in that player's own menu. -/
theorem region (W:(i:A)→C i→Set ℝ) (u:A→((i:A)→C i)→ℝ) :
    {P:A→ℝ|∃ a:(i:A)→C i,(∀ i,P i∈W i (a i)) ∧ (law a).Nash u}=
      ⋃ a∈{a:(i:A)→C i|∀ i (d:C i),u i (Function.update a i d)≤u i a},
        Set.pi Set.univ (fun i ↦ W i (a i)) := by
  ext P
  simp only [mem_ofPred_eq,nash_iff,mem_iUnion,mem_pi,mem_univ,forall_const]
  constructor <;> rintro ⟨a,ha,hb⟩ <;> exact ⟨a,hb,ha⟩

end
end MindFormal.A640SharedReports.MenuPure
