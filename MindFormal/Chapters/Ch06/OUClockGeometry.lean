import MindFormal.Equations.FirstCrossing
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

/-- SE1 SE19: exponential Brownian clock for positive OU rate. -/
def ouClock (ν t : ℝ) : ℝ := (Real.exp (2*ν*t)-1)/(2*ν)

/-- SE1 SE19: the actual curved upper boundary in Brownian clock time. -/
def ouBoundary (ν σ target start level v : ℝ) : ℝ :=
  ((level-target)*Real.sqrt (1+2*ν*v)+target-start)/σ

/-- SE1 SE19: tangent line at clock zero; these are precisely the chapter's
climb and shortfall coefficients, without substituting it for the curve. -/
def ouTangent (ν σ target start level v : ℝ) : ℝ :=
  (level-start)/σ+(ν*(level-target)/σ)*v

/-- SE1 SE19: chord of the curved boundary over the specified clock horizon. -/
def ouChord (ν σ target start level V v : ℝ) : ℝ :=
  (level-start)/σ+((level-target)*(Real.sqrt (1+2*ν*V)-1)/(σ*V))*v

/-- SE1 SE19, constant additive OU geometry. For positive rate and
nonnegative elapsed time, the exponential Brownian clock is nonnegative.
This supplies a genuine nonnegative Brownian evaluation time. -/
theorem ouClock_nonneg {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) : 0 ≤ ouClock ν t := by
  apply div_nonneg _ (by positivity : 0 ≤ 2*ν)
  exact sub_nonneg.mpr (Real.one_le_exp (by positivity))

/-- SE1 SE19, constant additive OU geometry. At nonzero rate and any real
time the exponential time change satisfies 1+2nu*v=exp(2nu*t), an exact
identity. Positivity of time is unnecessary for this algebraic identity. -/
theorem ouClock_identity {ν : ℝ} (hν : ν ≠ 0) (t : ℝ) :
    1+2*ν*ouClock ν t = Real.exp (2*ν*t) := by
  unfold ouClock
  field_simp
  ring

/-- SE1 SE19, constant additive OU geometry. For nonzero rate and real
time, sqrt(1+2nu*v(t)) is exp(nu*t). Thus the transformed fixed activity
threshold is curved in Brownian clock time, rather than affine. -/
theorem ouClock_sqrt {ν : ℝ} (hν : ν ≠ 0) (t : ℝ) :
    Real.sqrt (1+2*ν*ouClock ν t) = Real.exp (ν*t) := by
  rw [ouClock_identity hν]
  have he : Real.exp (2*ν*t) = Real.exp (ν*t)^2 := by
    rw [show 2*ν*t = ν*t+ν*t by ring,Real.exp_add,pow_two]
  rw [he,Real.sqrt_sq (Real.exp_nonneg _)]

/-- SE1 SE19: at a positive rate and positive elapsed time the Brownian
clock is strictly positive, so the chapter's square-root denominators and
the chord slope are not interpreted using division by zero. -/
theorem ouClock_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) : 0 < ouClock ν t := by
  exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))) (by positivity)

/-- SE1 SE19: exact transformation of the free Gaussian representation's
threshold. For positive rate/noise and arbitrary time, target, start, level
and real innovation value y, the exponentially scaled free endpoint exceeds
the level iff y exceeds the CURVED boundary at the exponential clock. This
is a pathwise algebraic identity, not a Brownian distribution assumption. -/
theorem ou_free_threshold_iff {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (target start level t y : ℝ) :
    level ≤ target+(start-target+σ*y)*Real.exp (-ν*t) ↔
      ouBoundary ν σ target start level (ouClock ν t) ≤ y := by
  have he : Real.exp (-ν*t)*Real.exp (ν*t) = 1 := by
    rw [← Real.exp_add,show -ν*t+ν*t = 0 by ring,Real.exp_zero]
  unfold ouBoundary
  rw [ouClock_sqrt hν.ne',div_le_iff₀ hσ]
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (ν*t))
    have hc := congrArg (fun q : ℝ ↦ (start-target+σ*y)*q) he
    nlinarith
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-ν*t))
    have hc := congrArg (fun q : ℝ ↦ (level-target)*q) he
    nlinarith

/-- SE1 SE19: below the level, the straight tangent strictly exceeds the
actual OU boundary at EVERY positive Brownian time. Hypotheses: nu,sigma,v>0
and target<level; start arbitrary. This disproves the affine-boundary
identification requested in ORDER 1883, without any stochastic premise. -/
theorem ouBoundary_lt_tangent {ν σ target start level v : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hT : target < level) (hv : 0 < v) :
    ouBoundary ν σ target start level v < ouTangent ν σ target start level v := by
  have harg : 0 ≤ 1+2*ν*v := by positivity
  have hsq := Real.sq_sqrt harg
  have hn := Real.sqrt_nonneg (1+2*ν*v)
  have hstrict : Real.sqrt (1+2*ν*v) < 1+ν*v := by
    nlinarith [sq_pos_of_pos (mul_pos hν hv)]
  have hm := mul_lt_mul_of_pos_left hstrict (sub_pos.mpr hT)
  unfold ouBoundary ouTangent
  apply (div_lt_iff₀ hσ).mpr
  field_simp at *
  nlinarith

/-- SE1 SE19: for nu>=0, sigma>0, target<=level and nonnegative Brownian
time, the curved free boundary lies below its initial tangent, including
clock zero. This gives the correct direction of the lower hit-event bound. -/
theorem ouBoundary_le_tangent {ν σ target start level v : ℝ}
    (hν : 0 ≤ ν) (hσ : 0 < σ) (hT : target ≤ level) (hv : 0 ≤ v) :
    ouBoundary ν σ target start level v ≤ ouTangent ν σ target start level v := by
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1+2*ν*v)
  have hs : Real.sqrt (1+2*ν*v) ≤ 1+ν*v := by
    nlinarith [Real.sqrt_nonneg (1+2*ν*v),sq_nonneg (ν*v)]
  have hm := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hT)
  unfold ouBoundary ouTangent
  apply (div_le_iff₀ hσ).mpr
  field_simp
  nlinarith

/-- SE1 SE19: concavity supplies the lower chord of the Brownian boundary.
For nu>=0, sigma,V>0, target<=level and 0<=v<=V, the chord is at most the
curved boundary. This proves the geometric premise for the upper passage
bound and retains the full curvature error instead of setting it to zero. -/
theorem ouChord_le_boundary {ν σ target start level V v : ℝ}
    (hν : 0 ≤ ν) (hσ : 0 < σ) (hT : target ≤ level) (hV : 0 < V)
    (hv : v ∈ Icc 0 V) :
    ouChord ν σ target start level V v ≤ ouBoundary ν σ target start level v := by
  have hq : 0 ≤ v/V := div_nonneg hv.1 hV.le
  have hq1 : v/V ≤ 1 := (div_le_one hV).mpr hv.2
  have hs := Real.strictConcaveOn_sqrt.concaveOn.2
    (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (show 1+2*ν*V ∈ Ici 0 by change 0 ≤ 1+2*ν*V; positivity)
    (sub_nonneg.mpr hq1) hq (show 1-v/V+v/V = 1 by ring)
  simp only [smul_eq_mul,Real.sqrt_one,mul_one] at hs
  have he : 1-v/V+(v/V)*(1+2*ν*V) = 1+2*ν*v := by field_simp; ring
  rw [he] at hs
  have hm := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hT)
  unfold ouChord ouBoundary
  apply (le_div_iff₀ hσ).mpr
  field_simp
  field_simp at hm
  rw [show 1+V*2*ν = 1+2*ν*V by ring,
    show 1+v*2*ν = 1+2*ν*v by ring] at hm
  nlinarith

/-- SE1 SE19, constant target below level. At positive rate, noise and
elapsed time, the transformed OU boundary is strictly below the chapter's
tangent line. In particular it is NOT that line. This is the precise
obstruction to calling the chapter's single two-tail expression exact for OU. -/
theorem ou_clock_boundary_ne_tangent {ν σ target start level t : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hT : target < level) (ht : 0 < t) :
    ouBoundary ν σ target start level (ouClock ν t) ≠
      ouTangent ν σ target start level (ouClock ν t) := by
  exact ne_of_lt (ouBoundary_lt_tangent hν hσ hT (ouClock_pos hν ht))

end
end MindFormal
