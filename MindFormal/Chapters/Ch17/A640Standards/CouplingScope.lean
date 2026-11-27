import MindFormal.Chapters.Ch17.A640Standards.PreparedCoupling
import MindFormal.Chapters.Ch17.A640Standards.MatchedCoefficients
import MindFormal.Tools.A640Standards.Approximation

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set FiniteDecision
open scoped BigOperators NNReal ENNReal

/-- A fair matching payoff is constant against the unchanged marginal.
Every mixed response is a best reply, while product play fails at z>0. -/
@[clause "19.63" 5]
theorem result_fair_matching_19_63_5_L641 {z : ℝ} (hz : 0 < z) :
    (∀ a : Bool,∑ b : Bool,BinaryCoupling.marginal (1/2) b*
      (if a=b then (1 : ℝ) else 0)=(1/2 : ℝ)) ∧
    (Finset.univ.sup' Finset.univ_nonempty (fun _ : Bool ↦ (1/2 : ℝ))-
      mean (BinaryCoupling.marginal (1/2)) (fun _ ↦ (1/2 : ℝ))=0) ∧
    ¬ (∀ s,BinaryCoupling.joint (1/2) z s=BinaryCoupling.independent (1/2) s) ∧
    MarkError.tv (BinaryCoupling.joint (1/2) z) (BinaryCoupling.independent (1/2))=z/2 := by
  refine ⟨?_,?_,?_,BinaryCoupling.fair_defect hz.le⟩
  · intro a; cases a <;> norm_num [BinaryCoupling.marginal]
  · norm_num [mean,BinaryCoupling.marginal]
  · rw [BinaryCoupling.product_iff (by norm_num)]
    exact hz.ne'

/-- SM3's stakes hold: multiplying every payoff by the same positive
constant preserves the Nash test for the same finite full joint law.
The product-play condition is retained separately in both tests. -/
@[clause "19.63" 5]
theorem result_scaled_best_responses_19_63_5_L641 {A : Type*} [Fintype A]
    {C : A → Type*} [∀ i, Fintype (C i)]
    (S : MenuGames.Law A C) (u : A → ((i : A) → C i) → ℝ)
    {c : ℝ} (hc : 0 < c) :
    S.Nash (fun i s ↦ c*u i s) ↔ S.Nash u := by
  have hp : ∀ i a,S.payoff (fun i s ↦ c*u i s) i a=c*S.payoff u i a := by
    intro i a
    unfold MenuGames.Law.payoff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _; ring
  unfold MenuGames.Law.Nash
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have hp' : S.payoff (fun i s ↦ c*u i s) i=(fun a ↦ c*S.payoff u i a) :=
    funext (hp i)
  rw [hp']
  exact StakesRamp.payoff_scaling (S.marginal i) (S.payoff u i) hc

/-- SM3's held linear world ramp: with positive relaxation rate and
nonzero ramp slope, starting at the initial target p, the convolution read
loses exact agreement with p+u t at outward time zero. -/
@[clause "19.63" 5]
theorem result_exact_ramp_exit_19_63_5_L641 {ν u : ℝ} (hν : 0 < ν) (hu : u ≠ 0)
    (p : ℝ) : FirstExit.outward (fun t ↦
      expConv ν p (fun s ↦ p+u*s) t=p+u*t)=0 := by
  apply FirstExit.immediate
  intro δ hδ
  refine ⟨δ/2,half_pos hδ,half_lt_self hδ,?_⟩
  intro he
  have ht : (0 : ℝ) < (δ/2 : ℝ≥0) := half_pos hδ
  have herr := StakesRamp.ramp_error hν ht.le p u
  rw [he,sub_self] at herr
  have hh := (HeldPool.rise_bounds hν ht).1
  unfold HeldPool.rise at hh
  exact (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hu) hν.ne')
    (ne_of_gt hh)) herr.symm

/-- SM3's world-stability calculation: at every finite nonnegative time,
a positive rate and tolerance with |u| at most rate times tolerance keep
the exact ramp lag strictly inside tolerance, including the equality case. -/
@[clause "19.63" 5]
theorem result_ramp_no_boundary_19_63_5_L641 {ν u ε t : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (ht : 0 ≤ t) (small : |u| ≤ ν * ε) :
    |-u/ν*(1-Real.exp (-ν*t))| < ε := by
  have he : 0 ≤ 1-Real.exp (-ν*t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [abs_mul,abs_div,abs_neg,abs_of_pos hν,abs_of_nonneg he]
  have hb : |u|/ν ≤ ε := (div_le_iff₀ hν).mpr (by nlinarith)
  have h := mul_le_mul_of_nonneg_right hb he
  have hp := Real.exp_pos (-ν*t)
  nlinarith

end
end MindFormal.A640Standards
