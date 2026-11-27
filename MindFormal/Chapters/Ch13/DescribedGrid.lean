import MindFormal.Chapters.Ch13.DescribedCash
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set

/-- Every adjacent switch is localized by the verified outer tests. The
complete comparator may be nonmonotone inside the interval and have several
roots. Spacing and numerical tolerance are charged together, exactly once. -/
theorem switch_interval {K : Type*} (amount : K → ℝ) (answer : K → Bool)
    (F : ℝ → ℝ) (Q e lo hi grid tolerance reported : ℝ)
    (hleft : ∀ j, amount j < lo → F (amount j) < Q-e)
    (hright : ∀ j, hi < amount j → Q+e < F (amount j))
    (htrue : ∀ j, F (amount j) < Q-e → answer j=true)
    (hfalse : ∀ j, Q+e < F (amount j) → answer j=false)
    (a b : K) (hab : amount a ≤ amount b) (hswitch : answer a ≠ answer b)
    (hspacing : amount b-amount a+tolerance ≤ grid)
    (hread : reported ∈ Icc (amount a-tolerance) (amount b+tolerance)) :
    reported ∈ Icc (lo-grid) (hi+grid) := by
  have hl : lo ≤ amount b := by
    by_contra hn
    have hbl : amount b < lo := lt_of_not_ge hn
    have ha := htrue a (hleft a (hab.trans_lt hbl))
    have hb := htrue b (hleft b hbl)
    exact hswitch (ha.trans hb.symm)
  have hr : amount a ≤ hi := by
    by_contra hn
    have hal : hi < amount a := lt_of_not_ge hn
    have ha := hfalse a (hright a hal)
    have hb := hfalse b (hright b (hal.trans_le hab))
    exact hswitch (ha.trans hb.symm)
  constructor <;> linarith [hread.1,hread.2]

/-- The lower derivative bound is on the complete comparator, including
the derivative of its amount-dependent residual. The mean value theorem
gives both outer tests at the exact e/slope distance from the root. -/
theorem slope_outer (F : ℝ → ℝ) {a b root Q e slope : ℝ}
    (hroot : root ∈ Icc a b) (hvalue : F root=Q) (hslope : 0 < slope) (he : 0 ≤ e)
    (hcont : ContinuousOn F (Icc a b))
    (hdiff : DifferentiableOn ℝ F (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, slope ≤ deriv F x) :
    (∀ x ∈ Icc a b, x < root-e/slope → F x < Q-e) ∧
    (∀ x ∈ Icc a b, root+e/slope < x → Q+e < F x) := by
  have hinc (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      slope*(y-x) ≤ F y-F x := by
    apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont
      (by simpa only [interior_Icc] using hdiff)
      (by simpa only [interior_Icc] using hderiv) x hx y hy hxy
  have hdist : 0 ≤ e/slope := div_nonneg he hslope.le
  constructor
  · intro x hx hfar
    have hi := hinc x root hx hroot (by linarith)
    have hh : e < slope*(root-x) := by
      have hh := (div_lt_iff₀ hslope).mp (show e/slope < root-x by linarith)
      nlinarith only [hh]
    rw [hvalue] at hi
    linarith
  · intro x hx hfar
    have hi := hinc root x hroot hx (by linarith)
    have hh : e < slope*(x-root) := by
      have hh := (div_lt_iff₀ hslope).mp (show e/slope < x-root by linarith)
      nlinarith only [hh]
    rw [hvalue] at hi
    linarith

/-- FF1.4's point error from the exact outer tests and a finite switch.
The sign is retained in the reported cash equivalent, so losses are not
silently treated as positive equivalent payments. -/
theorem signed_switch_error {K : Type*} (amount : K → ℝ) (answer : K → Bool)
    (F : ℝ → ℝ) (Q e root slope grid tolerance reported sign : ℝ)
    (hleft : ∀ j, amount j < root-e/slope → F (amount j) < Q-e)
    (hright : ∀ j, root+e/slope < amount j → Q+e < F (amount j))
    (htrue : ∀ j, F (amount j) < Q-e → answer j=true)
    (hfalse : ∀ j, Q+e < F (amount j) → answer j=false)
    (a b : K) (hab : amount a ≤ amount b) (hswitch : answer a ≠ answer b)
    (hspacing : amount b-amount a+tolerance ≤ grid)
    (hread : reported ∈ Icc (amount a-tolerance) (amount b+tolerance))
    (hsign : |sign|=1) :
    |sign*reported-sign*root| ≤ e/slope+grid := by
  have hh := switch_interval amount answer F Q e (root-e/slope) (root+e/slope)
    grid tolerance reported hleft hright htrue hfalse a b hab hswitch hspacing hread
  rw [← mul_sub,abs_mul,hsign,one_mul]
  exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

end
end MindFormal.DescribedChoice
