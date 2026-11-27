import MindFormal.Chapters.Ch07.ActRace
import Mathlib.Analysis.Convex.Deriv
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The common logarithmic read in LI1.3--4 and LI2.2. These evaluated
functions are named held-pattern / held-query comparisons, never actual noisy
paths. The full writer's parallel-row reduction is imported unchanged. -/
namespace MindFormal.LogarithmicPractice
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def retained (b p r t : ℝ) := b+p*Real.exp (-r*t)
def curve (K b p r t : ℝ) := -Real.log (1-retained b p r t)/K
def first (K b p r t : ℝ) := -(r*p*Real.exp (-r*t))/(K*(1-retained b p r t))
def second (K b p r t : ℝ) := r^2*p*Real.exp (-r*t)*(1-b)/(K*(1-retained b p r t)^2)

theorem retained_deriv (b p r t : ℝ) :
    HasDerivAt (retained b p r) (-r*p*Real.exp (-r*t)) t := by
  convert (((hasDerivAt_id t).const_mul (-r)).exp.const_mul p).const_add b using 1 <;>
    first | rfl | (dsimp; ring)

theorem derivatives {K b p r t : ℝ} (hK : K≠0) (ht : retained b p r t<1) :
    HasDerivAt (curve K b p r) (first K b p r t) t ∧
    HasDerivAt (first K b p r) (second K b p r t) t := by
  have hd := retained_deriv b p r t
  have hne : 1-retained b p r t ≠ 0 := by linarith
  constructor
  · convert (((hd.const_sub 1).log hne).neg.div_const K) using 1
    · rfl
    · dsimp only [first]
      field_simp
  · have hn := (((hasDerivAt_id t).const_mul (-r)).exp.const_mul (r*p)).neg
    have hden := (hd.const_sub 1).const_mul K
    convert hn.div hden (mul_ne_zero hK hne) using 1
    · rfl
    · dsimp only [second,retained,id,Pi.neg_apply]
      field_simp
      ring

theorem domain {b p r t : ℝ} (hp : 0<p) (hr : 0<r) (hbp : b+p<1) (ht : 0≤t) :
    retained b p r t<1 := by
  have h := Real.exp_le_one_iff.mpr (show -r*t≤0 by nlinarith)
  dsimp [retained]
  nlinarith

theorem shape {K b p r : ℝ} (hK : 0<K) (hp : 0<p) (hr : 0<r) (hbp : b+p<1) :
    (∀ t ∈ Ici (0:ℝ), HasDerivAt (curve K b p r) (first K b p r t) t ∧
      HasDerivAt (first K b p r) (second K b p r t) t ∧
      first K b p r t<0 ∧ 0<second K b p r t) ∧
    StrictAntiOn (curve K b p r) (Ici 0) ∧ StrictConvexOn ℝ (Ici 0) (curve K b p r) := by
  have hdom t (ht : t∈Ici (0:ℝ)) := domain hp hr hbp ht
  have hdiff t (ht : t∈Ici (0:ℝ)) := derivatives hK.ne' (hdom t ht)
  have hfirst t (ht : t∈Ici (0:ℝ)) : first K b p r t<0 := by
    dsimp only [first]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (mul_pos hK (by linarith [hdom t ht]))
  have hsecond t (ht : t∈Ici (0:ℝ)) : 0<second K b p r t := by
    have hb : 0<1-b := by linarith
    have hden : 0<1-retained b p r t := by linarith [hdom t ht]
    dsimp only [second]
    positivity
  have hc : ContinuousOn (curve K b p r) (Ici 0) := fun t ht ↦ (hdiff t ht).1.continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ici (0:ℝ), deriv (curve K b p r) t=first K b p r t :=
    fun t ht ↦ (hdiff t ht).1.deriv
  have hc' : ContinuousOn (first K b p r) (Ici 0) := fun t ht ↦ (hdiff t ht).2.continuousAt.continuousWithinAt
  refine ⟨fun t ht ↦ ⟨(hdiff t ht).1,(hdiff t ht).2,hfirst t ht,hsecond t ht⟩,?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ici 0) hc
    intro t ht
    rw [hderiv t (interior_subset ht)]
    exact hfirst t (interior_subset ht)
  · have hs : StrictMonoOn (first K b p r) (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) hc' (fun t ht ↦ by
        rw [(hdiff t (interior_subset ht)).2.deriv]
        exact hsecond t (interior_subset ht))
    apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hc
    intro x hx y hy hxy
    rw [hderiv x (interior_subset hx),hderiv y (interior_subset hy)]
    exact hs (interior_subset hx) (interior_subset hy) hxy

/-- Counted-time savings is the logarithmic read of the retained row. -/
theorem savings_identity {omega zi z0 zc zd : ℝ} (ho : omega ≠ 0)
    (h0 : 0<zi-z0) (hc : 0<zi-zc) (hd : 0<zi-zd)
    (hK : Real.log ((zi-z0)/(zi-zc)) ≠ 0) :
    1-((1/omega)*Real.log ((zi-zd)/(zi-zc)))/
        ((1/omega)*Real.log ((zi-z0)/(zi-zc))) =
      -Real.log (1-(zd-z0)/(zi-z0))/Real.log ((zi-z0)/(zi-zc)) := by
  have he : 1-(zd-z0)/(zi-z0)=(zi-zd)/(zi-z0) := by field_simp; ring
  rw [he,Real.log_div hd.ne' h0.ne',Real.log_div hd.ne' hc.ne',Real.log_div h0.ne' hc.ne']
  rw [Real.log_div h0.ne' hc.ne'] at hK
  field_simp [hK,ho]
  ring

/-- Inverting the held query and subtracting its limiting crossing yields LI2.2. -/
theorem latency_identity {nu target start threshold limit z gamma N : ℝ}
    (hn : nu ≠ 0) (hnum : 0<target-start) (hlim : 0<target-limit)
    (hdef : 0<1-z*Real.exp (-gamma*N))
    (calibration : target-threshold=(target-limit)*(1-z*Real.exp (-gamma*N))) :
    (1/nu)*Real.log ((target-start)/(target-threshold))-
      (1/nu)*Real.log ((target-start)/(target-limit))=curve nu 0 z gamma N := by
  have hden : 0<target-threshold := by rw [calibration]; positivity
  rw [Real.log_div hnum.ne' hden.ne',Real.log_div hnum.ne' hlim.ne',
    calibration,Real.log_mul hlim.ne' hdef.ne']
  dsimp [curve,retained]
  field_simp
  ring

end
end MindFormal.LogarithmicPractice
