import MindFormal.Tools.A695LearningValue.LearningKernels
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningKernels
noncomputable section
open Set MeasureTheory Real A595Carried.OmissionLeading

def flowX (a x t : ℝ) : ℝ := a+(x-a)*Real.exp (-t)
def flowR (a x r t : ℝ) : ℝ := a+(r-a+(x-a)*t)*Real.exp (-t)

theorem conv_flowX (a x r t : ℝ) :
    expConv 1 r (flowX a x) t=flowR a x r t := by
  have hpoint (s : ℝ) : Real.exp s*flowX a x s=a*Real.exp s+(x-a) := by
    unfold flowX
    have he : Real.exp s*Real.exp (-s)=1 := by rw [← Real.exp_add]; simp
    linear_combination (x-a)*he
  have hd (s : ℝ) : HasDerivAt (fun u ↦ a*Real.exp u+(x-a)*u)
      (a*Real.exp s+(x-a)) s := by
    convert ((Real.hasDerivAt_exp s).const_mul a).add
      ((hasDerivAt_id s).const_mul (x-a)) using 1
    · rfl
    · ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ a*Real.exp s+(x-a))).intervalIntegrable 0 t)
  simp only [expConv,one_mul,neg_one_mul]
  simp_rw [hpoint]
  rw [hi]
  have he : Real.exp (-t)*Real.exp t=1 := by rw [← Real.exp_add]; simp
  simp only [Real.exp_zero,mul_one,mul_zero,add_zero,flowR]
  linear_combination a*he

/-- The exact integral of the first-order writer through one constant
input phase. Receiver and sender retain their own entering coordinates. -/
def phaseDose (β u ai aj xi xj rj t : ℝ) : ℝ :=
  let c := (1-β)*u+β*ai
  let d := β*(xi-ai)
  let h := xj-aj
  let k := rj-aj
  aj*c*t+(aj*d+c*k)*Z0 t+c*h*Z1 t+d*k*Z0 (2*t)/2+d*h*Z1 (2*t)/4

theorem phaseDose_deriv (β u ai aj xi xj rj t : ℝ) :
    HasDerivAt (phaseDose β u ai aj xi xj rj)
      (flowR aj xj rj t*((1-β)*u+β*flowX ai xi t)) t := by
  let c := (1-β)*u+β*ai
  let d := β*(xi-ai)
  let h := xj-aj
  let k := rj-aj
  have h0 := (derivative_Z0 (2*t)).comp t ((hasDerivAt_id t).const_mul 2)
  have h1 := (derivative_Z1 (2*t)).comp t ((hasDerivAt_id t).const_mul 2)
  have hh := (((((hasDerivAt_id t).const_mul (aj*c)).add
    ((derivative_Z0 t).const_mul (aj*d+c*k))).add
    ((derivative_Z1 t).const_mul (c*h))).add
    ((h0.const_mul (d*k)).div_const 2)).add ((h1.const_mul (d*h)).div_const 4)
  convert hh using 1
  · rfl
  · dsimp [c,d,h,k,flowX,flowR,Z0,Z1]
    rw [show 2*t = t+t by ring,show -(t+t)= -t+-t by ring,Real.exp_add]
    ring

theorem phaseDose_integral (β u ai aj xi xj rj t : ℝ) :
    (∫ s in (0 : ℝ)..t,flowR aj xj rj s*((1-β)*u+β*flowX ai xi s)) =
      phaseDose β u ai aj xi xj rj t := by
  have hc : Continuous (fun s ↦ flowR aj xj rj s*((1-β)*u+β*flowX ai xi s)) := by
    unfold flowR flowX
    fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ phaseDose_deriv β u ai aj xi xj rj s) (hc.intervalIntegrable 0 t)
  simpa [phaseDose,Z0,Z1] using hh

theorem exponential_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a*t)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith) 0

theorem exponential_integral {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0,Real.exp (-a*t))=1/a := by
  simpa using integral_exp_mul_Ioi (a := -a) (by linarith) 0

theorem moment_integral {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0,t*Real.exp (-a*t))=1/a^2 := by
  have hh := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha
  have hΓ := Real.Gamma_nat_eq_factorial 1
  norm_num at hΓ
  norm_num [hΓ,Real.rpow_two,neg_mul] at hh
  simpa [one_div_pow] using hh

theorem moment_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t*Real.exp (-a*t)) (Ioi 0) := by
  by_contra hni
  have hz := integral_undef hni
  rw [moment_integral ha] at hz
  have hp : 0 < (1 : ℝ)/a^2 := by positivity
  linarith

/-- The complete blank tail includes binding from both overlapping
activity tails; it need not vanish when the sensory input vanishes. -/
theorem tail_integral (β xi xj rj : ℝ) :
    (∫ t : ℝ in Ioi 0,flowR 0 xj rj t*(β*flowX 0 xi t)) =
      β*xi*rj/2+β*xi*xj/4 := by
  have he (t : ℝ) : flowR 0 xj rj t*(β*flowX 0 xi t) =
      (β*xi*rj)*Real.exp (-2*t)+(β*xi*xj)*(t*Real.exp (-2*t)) := by
    unfold flowR flowX
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add]
    ring
  simp_rw [he]
  rw [integral_add ((exponential_integrable (by norm_num : (0 : ℝ) < 2)).const_mul _)
    ((moment_integrable (by norm_num : (0 : ℝ) < 2)).const_mul _),
    integral_const_mul,integral_const_mul,exponential_integral (by norm_num : (0 : ℝ) < 2),
    moment_integral (by norm_num : (0 : ℝ) < 2)]
  ring

def pairedDose (β x r t : ℝ) : ℝ := phaseDose β 1 (1/3) (1/3) x x r t

def twoPhaseCoefficient (β p gap : ℝ) : ℝ :=
  let x1 := flowX (1/3) 0 p
  let r1 := flowR (1/3) 0 0 p
  let xg := flowX 0 x1 gap
  let rg := flowR 0 x1 r1 gap
  let x2 := flowX (1/3) xg p
  let r2 := flowR (1/3) xg rg p
  pairedDose β 0 0 p+phaseDose β 0 0 0 x1 x1 r1 gap+
    pairedDose β xg rg p+(β*x2*r2/2+β*x2^2/4)

/-- Direct evaluation of the successive phases gives the same full
coefficient as the self and cross-kernel decomposition. -/
theorem twoPhaseCoefficient_eq (β p gap : ℝ) :
    twoPhaseCoefficient β p gap=twoCoefficient β p gap := by
  unfold twoPhaseCoefficient pairedDose phaseDose flowX flowR twoCoefficient
    b0 b1 integratedZ1 Z0 Z1
  rw [show -(2*p)=(-p)+(-p) by ring,Real.exp_add,
    show -(2*gap)=(-gap)+(-gap) by ring,Real.exp_add]
  ring

theorem blank_tail_conservation (β xi xj rj t : ℝ) :
    phaseDose β 0 0 0 xi xj rj t+
      β*flowX 0 xi t*flowR 0 xj rj t/2+
      β*flowX 0 xi t*flowX 0 xj t/4=β*xi*rj/2+β*xi*xj/4 := by
  unfold phaseDose flowX flowR Z0 Z1
  rw [show -(2*t)=(-t)+(-t) by ring,Real.exp_add]
  ring

end
end MindFormal.A695LearningValue.LearningKernels
