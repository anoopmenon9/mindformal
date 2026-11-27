import MindFormal.Tools.RetellingSeparation.ConvolutionLead

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- The comparison target of one visit. Endpoints have the preceding-side
convention of stepJump, which leaves every convolution unchanged. -/
def visitTarget (cut ρ b t : ℝ) : ℝ :=
  Page.stepJump cut b t - Page.stepJump (cut + ρ) b t

theorem visitTarget_integrable (cut ρ b s t : ℝ) :
    IntervalIntegrable (visitTarget cut ρ b) volume s t :=
  (Page.stepJump_integrable cut b s t).sub (Page.stepJump_integrable (cut + ρ) b s t)

theorem visitTarget_nonnegative {cut ρ b t : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b) :
    0 ≤ visitTarget cut ρ b t := by
  dsimp [visitTarget, Page.stepJump]
  split_ifs <;> linarith

def visitsTarget {K : Type*} [Fintype K] (cut height : K → ℝ) (ρ t : ℝ) : ℝ :=
  ∑ k, visitTarget (cut k) ρ (height k) t

theorem visitsTarget_integrable {K : Type*} [Fintype K]
    (cut height : K → ℝ) (ρ s t : ℝ) :
    IntervalIntegrable (visitsTarget cut height ρ) volume s t := by
  convert IntervalIntegrable.sum Finset.univ
    (fun k _ ↦ visitTarget_integrable (cut k) ρ (height k) s t) using 1
  ext u
  simp only [visitsTarget, Finset.sum_apply]

theorem visitsTarget_nonnegative {K : Type*} [Fintype K]
    (cut height : K → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hb : ∀ k, 0 ≤ height k) (t : ℝ) :
    0 ≤ visitsTarget cut height ρ t :=
  Finset.sum_nonneg (fun k _ ↦ visitTarget_nonnegative hρ (hb k))

/-- Exact discounted contribution of one selected visit, including a test
during that visit and a visit after the test. -/
theorem expConv_visit {ν cut ρ b D : ℝ} (hν : 0 < ν) (hc : 0 ≤ cut)
    (hρ : 0 ≤ ρ) (hD : 0 ≤ D) :
    expConv ν 0 (visitTarget cut ρ b) D =
      if cut < D then b * (Real.exp (-ν * (D - min D (cut + ρ))) -
        Real.exp (-ν * (D - cut))) else 0 := by
  have hs := RetellingSeparation.expConv_sub_exact (ν := ν) (x := 0) (y := 0)
    (Page.stepJump_integrable cut b 0 D) (Page.stepJump_integrable (cut + ρ) b 0 D)
  simp only [sub_self] at hs
  rw [show visitTarget cut ρ b = (fun u ↦ Page.stepJump cut b u - Page.stepJump (cut + ρ) b u) from rfl,
    ← hs, Page.expConv_stepJump hν hc hD,
    Page.expConv_stepJump hν (add_nonneg hc hρ) hD]
  by_cases hcd : cut < D
  · rw [ite_eq_left hcd, ite_eq_left hcd]
    by_cases hend : cut + ρ < D
    · rw [ite_eq_left hend, min_eq_right hend.le]
      ring
    · rw [ite_eq_right hend, min_eq_left (le_of_not_gt hend)]
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  · have hend : ¬cut + ρ < D := by linarith
    simp only [ite_eq_right hcd, ite_eq_right hend, sub_self]

/-- Formula (20.5), for all finite selected return times and their individual
refresh budgets. Disjointness is needed when identifying these pulses with a
native itinerary, not for the linear integration identity itself. -/
theorem expConv_visits {K : Type*} [Fintype K] {ν ρ D : ℝ}
    (hν : 0 < ν) (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (cut height : K → ℝ) (hc : ∀ k, 0 ≤ cut k) (xₑ : ℝ) :
    expConv ν xₑ (visitsTarget cut height ρ) D =
      xₑ * Real.exp (-ν * D) +
        ∑ k, if cut k < D then height k *
          (Real.exp (-ν * (D - min D (cut k + ρ))) -
            Real.exp (-ν * (D - cut k))) else 0 := by
  have hsum : expConv ν 0 (visitsTarget cut height ρ) D =
      ∑ k, expConv ν 0 (visitTarget (cut k) ρ (height k)) D := by
    simp_rw [expConv_eq, mul_zero, zero_add]
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum]
    · congr 1
      exact intervalIntegral.integral_congr fun _ _ ↦ Finset.mul_sum _ _ _
    · intro k _
      exact (visitTarget_integrable (cut k) ρ (height k) 0 D).continuousOn_mul (by fun_prop)
  have hsplit : expConv ν xₑ (visitsTarget cut height ρ) D =
      xₑ * Real.exp (-ν * D) + expConv ν 0 (visitsTarget cut height ρ) D := by
    simp only [expConv]
    ring
  rw [hsplit, hsum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ expConv_visit hν (hc k) hρ hD

theorem visit_contribution_positive {ν cut ρ b D : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hb : 0 < b) (hc : cut < D) :
    0 < b * (Real.exp (-ν * (D - min D (cut + ρ))) -
      Real.exp (-ν * (D - cut))) := by
  apply mul_pos hb
  apply sub_pos.mpr
  apply Real.exp_lt_exp.mpr
  have hm : cut < min D (cut + ρ) := lt_min hc (by linarith)
  nlinarith

end
end MindFormal.A881NativeBudgets
