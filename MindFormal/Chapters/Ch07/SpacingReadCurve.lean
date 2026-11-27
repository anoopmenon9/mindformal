import MindFormal.Chapters.Ch07.SpacingConvolution
import MindFormal.Chapters.Ch07.SpacingPeak
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! SP8's endpoint filters and SP10's normalized delayed answer coefficient. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace SpacingReadCurve

def impulseActivity (t : ℝ) := Real.exp (-t)/3
def impulseTrace (lam t : ℝ) := lam*(Real.exp (-lam*t)-Real.exp (-t))/(3*(1-lam))
def activity (p ell d : ℝ) := ∫ v in (0:ℝ)..p,
  impulseActivity (d+v)+impulseActivity (d+p+ell+v)
def trace (lam p ell d : ℝ) := ∫ v in (0:ℝ)..p,
  impulseTrace lam (d+v)+impulseTrace lam (d+p+ell+v)
def xp (p : ℝ) := (1-Real.exp (-p))/3

def read (p probe delta K ell : ℝ) :=
  xp p*Real.exp (-delta)*(1+Real.exp (-p-ell))*Real.exp (-probe)+
    (1-(1+probe)*Real.exp (-probe))/4*K

def response (probe : ℝ) := (1-(1+probe)*Real.exp (-probe))/4
def residual (p probe delta : ℝ) := xp p*Real.exp (-(delta+p+probe))/response probe

theorem shifted {a : ℝ} (ha : a ≠ 0) (p d : ℝ) :
    (∫ v in (0:ℝ)..p, Real.exp (-a*(d+v)))=
      Real.exp (-a*d)*(1-Real.exp (-a*p))/a := by
  rw [show (fun v ↦ Real.exp (-a*(d+v)))=
    (fun v ↦ Real.exp (-a*d)*Real.exp (-a*v)) by
      funext v;rw [← Real.exp_add];congr 1;ring,
    intervalIntegral.integral_const_mul,integral_exp_neg ha]
  ring

theorem endpoint (p ell d : ℝ) : activity p ell d=xp p*Real.exp (-d)*(1+Real.exp (-p-ell)) := by
  unfold activity impulseActivity
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_div,intervalIntegral.integral_div]
  have h1 : (1:ℝ) ≠ 0 := by norm_num
  have hs1 := shifted h1 p d
  have hs2 := shifted h1 p (d+p+ell)
  simp only [neg_mul,one_mul,div_one] at hs1 hs2
  rw [hs1,hs2,show -(d+p+ell)= -d+(-p-ell) by ring,Real.exp_add]
  unfold xp
  ring

theorem trace_endpoint {lam : ℝ} (hl : lam ≠ 0) (h1 : 1-lam ≠ 0) (p ell d : ℝ) :
    trace lam p ell d=(1-Real.exp (-lam*p))/(3*(1-lam))*Real.exp (-lam*d)*
      (1+Real.exp (-lam*(p+ell)))-
      lam*xp p/(1-lam)*Real.exp (-d)*(1+Real.exp (-p-ell)) := by
  have hf (D : ℝ) : (∫ v in (0:ℝ)..p, impulseTrace lam (D+v))=
      (Real.exp (-lam*D)*(1-Real.exp (-lam*p))-
        lam*Real.exp (-D)*(1-Real.exp (-p)))/(3*(1-lam)) := by
    unfold impulseTrace
    rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),shifted hl]
    have hs := shifted (by norm_num : (1:ℝ) ≠ 0) p D
    simp only [neg_mul,one_mul,div_one] at hs
    rw [hs]
    field_simp
  unfold trace
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by unfold impulseTrace;fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold impulseTrace;fun_prop) _ _),hf,hf]
  rw [show -lam*(d+p+ell)= -lam*d+-lam*(p+ell) by ring,Real.exp_add,
    show -(d+p+ell)= -d+(-p-ell) by ring,Real.exp_add]
  unfold xp
  field_simp
  ring

/-- SP10 is the normalized residual-plus-evoked endpoint, with SP7
substituted. It retains the gap-dependent carried activity. -/
theorem normalize {L : Type*} [Fintype L] (beta p probe delta ell : ℝ)
    (rate weight : L → ℝ) (hrate : ∀ l, rate l ≠ 0)
    (hresponse : response probe ≠ 0) :
    read p probe delta (SpacingSpectrum.coefficient beta p rate weight ell) ell/response probe=
      SpacingPeak.score (SpacingSpectrum.base beta p rate weight) p
        (SpacingSpectrum.fast beta p rate weight) (residual p probe delta)
        rate (SpacingSpectrum.slow beta p rate weight) ell := by
  rw [SpacingSpectrum.evaluate beta p ell rate weight hrate]
  have he : Real.exp (-(delta+p+probe))*Real.exp p=
      Real.exp (-delta)*Real.exp (-probe) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp (-(delta+p+probe))*Real.exp (-ell)=
      Real.exp (-delta)*Real.exp (-probe)*Real.exp (-p-ell) := by
    simp_rw [← Real.exp_add]
    congr 1
    ring
  have hc : xp p*Real.exp (-delta)*(1+Real.exp (-p-ell))*Real.exp (-probe)=
      xp p*Real.exp (-(delta+p+probe))*(Real.exp p+Real.exp (-ell)) := by
    linear_combination -(xp p)*he-(xp p)*he2
  unfold read SpacingPeak.score residual
  change (_+response probe*_)/response probe=_
  rw [hc]
  field_simp [hresponse]
  ring

/-- Positive finite probe duration gives a strictly positive normalizer. -/
theorem response_pos {probe : ℝ} (hp : 0 < probe) : 0 < response probe := by
  have he := Real.add_one_lt_exp hp.ne'
  have hmul : (1+probe)*Real.exp (-probe) < 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr (by linarith)
  unfold response
  linarith

theorem xp_pos {p : ℝ} (hp : 0 < p) : 0 < xp p := by
  have he : Real.exp (-p) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold xp
  linarith

theorem residual_factor (p probe delta : ℝ) :
    residual p probe delta=(xp p*Real.exp (-(p+probe))/response probe)*Real.exp (-delta) := by
  unfold residual
  rw [show -(delta+p+probe)=-(p+probe)+(-delta) by ring,Real.exp_add]
  ring

/-- The finite-delay coefficient is the complete convergent coefficient
minus the evaluated remaining binding writes, with the endpoint filters
computed from the two finite presentations. -/
def finiteCoefficient {L : Type*} [Fintype L] (beta p : ℝ) (rate weight : L → ℝ)
    (ell d : ℝ) :=
  SpacingSpectrum.coefficient beta p rate weight ell-beta*∑ l, weight l*
    (∫ t : ℝ in Ioi 0, (activity p ell d*Real.exp (-t))*
      (trace (rate l) p ell d*Real.exp (-rate l*t)+rate l*activity p ell d*
        (Real.exp (-rate l*t)-Real.exp (-t))/(1-rate l)))

theorem finite_evaluate {L : Type*} [Fintype L] (beta p : ℝ) (rate weight : L → ℝ)
    (hrate : ∀ l, 0 < rate l ∧ rate l < 1) (ell d : ℝ) :
    finiteCoefficient beta p rate weight ell d=
      SpacingSpectrum.base beta p rate weight+
      (∑ l, SpacingSpectrum.slow beta p rate weight l*Real.exp (-rate l*ell))-
      SpacingSpectrum.fast beta p rate weight*Real.exp (-ell)-
      beta*∑ l, weight l*(activity p ell d*trace (rate l) p ell d/(1+rate l)+
        rate l*(activity p ell d)^2/(2*(1+rate l))) := by
  unfold finiteCoefficient
  rw [SpacingSpectrum.evaluate beta p ell rate weight (fun l ↦ (hrate l).1.ne')]
  simp_rw [SpacingConvolution.slow_tail (hrate _).1 (hrate _).2]

end SpacingReadCurve
end
end MindFormal
