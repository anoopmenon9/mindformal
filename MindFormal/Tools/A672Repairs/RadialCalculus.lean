import MindFormal.Tools.A672Repairs.RadialLimit
import MindFormal.Tools.GroupsWorld.FiniteRowIto
import MindFormal.Tools.GroupsWorld.StochasticMean

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A672Repairs
noncomputable section
open GroupsWorld
open scoped BigOperators
attribute [local instance] Classical.decEq
variable {D : Type*} [Fintype D]

def energyD (x : D → ℝ) : (D → ℝ) →L[ℝ] ℝ :=
  ∑ k,(2*x k) • ContinuousLinearMap.proj k

theorem energy_hasFDeriv (x : D → ℝ) : HasFDerivAt energy (energyD x) x := by
  apply HasFDerivAt.fun_sum
  intro k _
  simpa only [two_smul,← two_mul,show 2-1=1 from rfl,pow_one,ContinuousLinearMap.proj_apply] using
    ((ContinuousLinearMap.proj k : (D → ℝ) →L[ℝ] ℝ).hasFDerivAt.pow 2)

theorem energyD_basis (x : D → ℝ) (i : D) : energyD x (stateBasis i)=2*x i := by
  simp [energyD,stateBasis,Pi.single_apply,eq_comm]

def radial (R : ℝ) (x : D → ℝ) : ℝ := R*(1-radialWeight R (energy x))

theorem radial_smooth (R : ℝ) : ContDiff ℝ 2 (radial R : (D → ℝ) → ℝ) := by
  unfold radial radialWeight energy
  fun_prop

theorem weight_hasFDeriv (R : ℝ) (x : D → ℝ) :
    HasFDerivAt (fun y ↦ radialWeight R (energy y))
      (Real.exp (-energy x/R) • ((-R⁻¹) • energyD x)) x := by
  have he (y : D → ℝ) : -energy y/R=(-R⁻¹)*energy y := by ring
  simpa only [radialWeight,he] using ((energy_hasFDeriv x).const_mul (-R⁻¹)).exp

theorem radial_fderiv {R : ℝ} (hR : 0 < R) (x : D → ℝ) :
    fderiv ℝ (radial R) x=radialWeight R (energy x) • energyD x := by
  have hh := (((weight_hasFDeriv R x).const_sub 1).const_mul R).fderiv
  rw [show (fun y : D → ℝ ↦ R*(1-radialWeight R (energy y)))=radial R from rfl] at hh
  rw [hh]
  ext v
  simp only [smul_apply,neg_apply,
    smul_eq_mul,radialWeight]
  field_simp [hR.ne']

theorem radial_first {R : ℝ} (hR : 0 < R) (x : D → ℝ) (i : D) :
    stateFirst (radial R) x i=2*radialWeight R (energy x)*x i := by
  rw [stateFirst,radial_fderiv hR]
  simp only [smul_apply,smul_eq_mul,energyD_basis]
  ring

theorem radial_second {R : ℝ} (hR : 0 < R) (x : D → ℝ) (i j : D) :
    stateSecond (radial R) x i j=
      2*radialWeight R (energy x)*(if i=j then 1 else 0)-
        (4/R)*radialWeight R (energy x)*x i*x j := by
  have hd : HasFDerivAt energyD
      (∑ k,((2:ℝ) • (ContinuousLinearMap.proj k : (D → ℝ) →L[ℝ] ℝ)).smulRight
        (ContinuousLinearMap.proj k)) x := by
    apply HasFDerivAt.fun_sum
    intro k _
    exact (((ContinuousLinearMap.proj k : (D → ℝ) →L[ℝ] ℝ).hasFDerivAt.const_mul 2).smul_const
      (ContinuousLinearMap.proj k))
  have hh := ((weight_hasFDeriv R x).smul hd).fderiv
  change fderiv ℝ (fun y ↦ radialWeight R (energy y) • energyD y) x = _ at hh
  change fderiv ℝ (fun y ↦ fderiv ℝ (radial R) y) x (stateBasis i) (stateBasis j)=_
  simp_rw [radial_fderiv hR]
  rw [hh]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,sum_apply,smul_eq_mul,energyD_basis]
  simp only [stateBasis,Pi.single_apply,ContinuousLinearMap.proj_apply,
    neg_mul,mul_neg,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [show (j=i) ↔ (i=j) from eq_comm]
  unfold radialWeight
  field_simp [hR.ne']
  ring

theorem radial_gradient_bound {R : ℝ} (hR : 0 < R) (x : D → ℝ) (i : D) :
    |stateFirst (radial R) x i| ≤ 2*(1+R) := by
  have hv : 0 ≤ energy x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw := radialWeight_bounds hR hv
  have hxi : (x i)^2 ≤ energy x :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hx : |x i| ≤ 1+energy x := by
    have hs := sq_abs (x i)
    nlinarith only [sq_nonneg (|x i|-1),hxi,hs]
  have hvw : radialWeight R (energy x)*energy x ≤ R := by
    have hh := mul_le_mul_of_nonneg_right hw.2.2 hR.le
    have he : energy x / R * radialWeight R (energy x) * R =
        radialWeight R (energy x)*energy x := by field_simp
    rw [he,one_mul] at hh
    exact hh
  rw [radial_first hR,abs_mul,abs_mul,abs_of_nonneg hw.1]
  norm_num only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2*radialWeight R (energy x)*(1+energy x)  :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) hw.1)
    _ ≤ 2*(1+R) := by nlinarith only [hw.2.1,hvw]

theorem radial_bounds {R : ℝ} (hR : 0 < R) (x : D → ℝ) :
    0 ≤ radial R x ∧ radial R x ≤ R := by
  have hw := radialWeight_bounds hR (show 0 ≤ energy x from
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  unfold radial
  constructor
  · exact mul_nonneg hR.le (sub_nonneg.mpr hw.2.1)
  · nlinarith only [mul_nonneg hR.le hw.1]

end
end MindFormal.A672Repairs
