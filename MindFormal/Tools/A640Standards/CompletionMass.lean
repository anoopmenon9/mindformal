import MindFormal.Tools.A640Standards.MarkError

set_option linter.style.header false

namespace MindFormal.A640Standards.CompletionMass
noncomputable section
open FiniteDecision
open scoped BigOperators

variable {M : Type*} [Fintype M]

def accepted (p : M → ℝ) (ok : M → Bool) : ℝ :=
  ∑ m, if ok m then p m else 0

def conditioned (p : M → ℝ) (ok : M → Bool) (m : M) : ℝ :=
  if ok m then p m / accepted p ok else 0

theorem accepted_bounds (p : M → ℝ) (ok : M → Bool) (hp : Probability p) :
    0 ≤ accepted p ok ∧ accepted p ok ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro m _
    split_ifs <;> first | exact hp.1 m | rfl
  · rw [← hp.2]
    apply Finset.sum_le_sum
    intro m _
    split_ifs <;> first | exact le_rfl | exact hp.1 m

/-- Completion conditions the whole mark law. The discarded mass includes
missing acts and every off-menu act, with no independence assumption. -/
theorem probability (p : M → ℝ) (ok : M → Bool) (hp : Probability p)
    (positive : 0 < accepted p ok) : Probability (conditioned p ok) := by
  constructor
  · intro m
    unfold conditioned
    split_ifs
    · exact div_nonneg (hp.1 m) positive.le
    · rfl
  · have he : conditioned p ok =
        fun m ↦ (if ok m then p m else 0) / accepted p ok := by
      funext m
      unfold conditioned
      split_ifs <;> simp
    rw [he, ← Finset.sum_div]
    exact div_self positive.ne'

/-- Removing a subset and renormalizing costs exactly its missing mass
in total variation on the original, fully labelled mark space. -/
theorem distance (p : M → ℝ) (ok : M → Bool) (hp : Probability p)
    (positive : 0 < accepted p ok) :
    MarkError.tv p (conditioned p ok) = 1 - accepted p ok := by
  have hd := (accepted_bounds p ok hp).2
  have hsplit : (∑ m, if ok m then p m else 0) +
      (∑ m, if ok m then 0 else p m) = 1 := by
    rw [← Finset.sum_add_distrib]
    convert hp.2 using 1
    apply Finset.sum_congr rfl
    intro m _
    cases ok m <;> simp
  have he (m : M) : |p m - conditioned p ok m| =
      (if ok m then p m else 0) / accepted p ok -
        (if ok m then p m else 0) + (if ok m then 0 else p m) := by
    cases hm : ok m
    · simp [conditioned, hm, abs_of_nonneg (hp.1 m)]
    · have hle : p m ≤ p m / accepted p ok := by
        apply (le_div_iff₀ positive).mpr
        nlinarith [hp.1 m]
      simp [conditioned, hm, abs_of_nonpos (sub_nonpos.mpr hle)]
  unfold MarkError.tv
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  change (accepted p ok / accepted p ok - accepted p ok + _) / 2 = _
  rw [div_self positive.ne']
  change accepted p ok + _ = 1 at hsplit
  linarith

theorem decoded_distance {C : Type*} [Fintype C]
    (p : M → ℝ) (ok : M → Bool) (hp : Probability p)
    (positive : 0 < accepted p ok) (decode : M → C) :
    MarkError.tv (MarkError.push p decode)
      (MarkError.push (conditioned p ok) decode) ≤ 1 - accepted p ok := by
  exact (MarkError.push_contraction p (conditioned p ok) decode).trans_eq
    (distance p ok hp positive)

end
end MindFormal.A640Standards.CompletionMass
