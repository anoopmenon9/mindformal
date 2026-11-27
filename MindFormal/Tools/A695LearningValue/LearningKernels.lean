import MindFormal.Tools.A595Carried.OmissionFilters
import MindFormal.Tools.A695LearningValue.PowerIntegral
import Mathlib.Analysis.Calculus.MeanValue

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningKernels
noncomputable section
open Set MeasureTheory A595Carried.OmissionLeading

def b0 (β : ℝ) : ℝ := β/18
def b1 (β : ℝ) : ℝ := (1-β)/3+β/18
def kernel (β z : ℝ) : ℝ := Real.exp (-z)*(b0 β+b1 β*z)
def integratedZ1 (t : ℝ) : ℝ := t-2+(t+2)*Real.exp (-t)

theorem integral_Z0 (t : ℝ) : (∫ s in (0 : ℝ)..t,Z0 s)=t-Z0 t := by
  have hd (s : ℝ) : HasDerivAt (fun z : ℝ ↦ z-Z0 z) (Z0 s) s := by
    convert (hasDerivAt_id s).sub (derivative_Z0 s) using 1
    · rfl
    · rfl
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by unfold Z0; fun_prop : Continuous Z0).intervalIntegrable 0 t)
  simpa only [Z0,neg_zero,Real.exp_zero,sub_self,sub_zero] using hh

theorem integratedZ1_deriv (t : ℝ) :
    HasDerivAt integratedZ1 (Z1 t) t := by
  convert ((hasDerivAt_id t).sub_const 2).add
    (((hasDerivAt_id t).add_const 2).mul ((hasDerivAt_id t).neg.exp)) using 1
  · rfl
  · simp only [Z1,id_eq,Pi.neg_apply]
    ring

theorem integral_Z1 (t : ℝ) : (∫ s in (0 : ℝ)..t,Z1 s)=integratedZ1 t := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ integratedZ1_deriv s)
    ((by unfold Z1; fun_prop : Continuous Z1).intervalIntegrable 0 t)
  simpa [integratedZ1] using hh

theorem integral_exp (t : ℝ) : (∫ s in (0 : ℝ)..t,Real.exp (-s))=Z0 t := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ derivative_Z0 s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-s))).intervalIntegrable 0 t)
  simp [Z0] at hh ⊢

theorem integral_moment (t : ℝ) :
    (∫ s in (0 : ℝ)..t,s*Real.exp (-s))=Z1 t := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ derivative_Z1 s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ s*Real.exp (-s))).intervalIntegrable 0 t)
  simpa [Z1] using hh

theorem Z0_bounds {p : ℝ} (hp : 0 ≤ p) : 0 ≤ Z0 p ∧ Z0 p ≤ p := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  have hl := Real.add_one_le_exp (-p)
  dsimp [Z0]
  constructor <;> linarith

theorem Z1_bounds {p : ℝ} (hp : 0 ≤ p) : 0 ≤ Z1 p ∧ Z1 p ≤ p^2/2 := by
  rw [← integral_moment]
  constructor
  · exact intervalIntegral.integral_nonneg hp
      (fun s hs ↦ mul_nonneg hs.1 (Real.exp_pos _).le)
  · have hh := intervalIntegral.integral_mono_on (μ := volume) hp
      ((by fun_prop : Continuous (fun s : ℝ ↦ s*Real.exp (-s))).intervalIntegrable 0 p)
      (continuous_id.intervalIntegrable 0 p) (by
        intro s hs
        exact mul_le_of_le_one_right hs.1 (Real.exp_le_one_iff.mpr (by linarith [hs.1])))
    change (∫ s in (0 : ℝ)..p,s*Real.exp (-s)) ≤ ∫ s in (0 : ℝ)..p,s at hh
    rw [integral_id] at hh
    norm_num at hh
    exact hh

theorem Z0_error {p : ℝ} (hp : 0 ≤ p) : |Z0 p-p| ≤ p^2/2 := by
  have hh := integral_power_error (fun s ↦ Real.exp (-s)) (fun _ ↦ 1) 1 1 hp
    ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-s))).intervalIntegrable 0 p)
    (continuous_const.intervalIntegrable 0 p) (by
      intro s hs
      have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
      have hl := Real.add_one_le_exp (-s)
      rw [abs_of_nonpos (by linarith)]
      simp only [pow_one,one_mul]
      linarith)
  rw [integral_exp] at hh
  norm_num at hh
  exact hh

theorem Z0_integrated_error {p : ℝ} (hp : 0 ≤ p) :
    |p-Z0 p-p^2/2| ≤ p^3/6 := by
  have hh := integral_power_error Z0 (fun s ↦ s) 2 (1/2) hp
    ((by unfold Z0; fun_prop : Continuous Z0).intervalIntegrable 0 p)
    (continuous_id.intervalIntegrable 0 p)
    (fun s hs ↦ by
      convert Z0_error hs.1 using 1; ring)
  rw [integral_Z0,integral_id] at hh
  norm_num only [zero_pow,sub_zero] at hh
  convert hh using 1; ring

theorem Z1_integrated_bound {p : ℝ} (hp : 0 ≤ p) :
    |integratedZ1 p| ≤ p^3/6 := by
  have hh := integral_power_error Z1 (fun _ ↦ 0) 2 (1/2) hp
    ((by unfold Z1; fun_prop : Continuous Z1).intervalIntegrable 0 p)
    (continuous_const.intervalIntegrable 0 p) (by
      intro s hs
      rw [sub_zero,abs_of_nonneg (Z1_bounds hs.1).1]
      convert (Z1_bounds hs.1).2 using 1; ring)
  rw [integral_Z1] at hh
  norm_num at hh
  nlinarith

/-- The complete coefficient for two equal rectangular presentations.
The first bracket contains both self writes; the second contains the
correction cross write and both binding cross writes, with the full tail. -/
def twoCoefficient (β p gap : ℝ) : ℝ :=
  2*(b0 β*(p-Z0 p)+b1 β*integratedZ1 p)+
    Real.exp (-gap)*((b0 β+b1 β*gap)*(Z0 p)^2+2*b1 β*Z0 p*Z1 p)

theorem coefficient_bounds {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    (0 ≤ b0 β ∧ b0 β ≤ 1) ∧ (0 ≤ b1 β ∧ b1 β ≤ 1) := by
  dsimp [b0,b1]
  constructor <;> constructor <;> linarith

/-- Uniform short-presentation remainder on every compact gap interval. -/
theorem twoCoefficient_error {β p gap L : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hp : 0 ≤ p)
    (hg : gap ∈ Icc 0 L) :
    |twoCoefficient β p gap-p^2*(b0 β+kernel β gap)| ≤ (L+3)*p^3 := by
  have hc := coefficient_bounds hβ hβ1
  have hz := Z0_bounds hp
  have hr := Z1_bounds hp
  have he := Z0_error hp
  have he0 := Z0_integrated_error hp
  have he1 := Z1_integrated_bound hp
  have hsq : |(Z0 p)^2-p^2| ≤ p^3 := by
    rw [show (Z0 p)^2-p^2=(Z0 p-p)*(Z0 p+p) by ring,abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ Z0 p+p)]
    have hh := mul_le_mul he (by linarith : Z0 p+p ≤ 2*p)
      (by linarith : 0 ≤ Z0 p+p) (by positivity : 0 ≤ p^2/2)
    nlinarith
  have hprod : |Z0 p*Z1 p| ≤ p^3/2 := by
    rw [abs_of_nonneg (mul_nonneg hz.1 hr.1)]
    have hh := mul_le_mul hz.2 hr.2 hr.1 hp
    nlinarith
  have hcg : |b0 β+b1 β*gap| ≤ 1+L := by
    rw [abs_of_nonneg (add_nonneg hc.1.1 (mul_nonneg hc.2.1 hg.1))]
    nlinarith [hg.1,hg.2,mul_nonneg (sub_nonneg.mpr hc.2.2) hg.1]
  have hex : |Real.exp (-gap)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg.1)
  have hself : |2*(b0 β*(p-Z0 p-p^2/2)+b1 β*integratedZ1 p)| ≤ 2*p^3/3 := by
    rw [abs_mul]
    have h0 : |b0 β*(p-Z0 p-p^2/2)| ≤ p^3/6 := by
      rw [abs_mul,abs_of_nonneg hc.1.1]
      exact (mul_le_mul_of_nonneg_left he0 hc.1.1).trans
        (mul_le_of_le_one_left (by positivity) hc.1.2)
    have h1 : |b1 β*integratedZ1 p| ≤ p^3/6 := by
      rw [abs_mul,abs_of_nonneg hc.2.1]
      exact (mul_le_mul_of_nonneg_left he1 hc.2.1).trans
        (mul_le_of_le_one_left (by positivity) hc.2.2)
    have hh := (abs_add_le _ _).trans (add_le_add h0 h1)
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hcross : |Real.exp (-gap)*((b0 β+b1 β*gap)*((Z0 p)^2-p^2)+
      2*b1 β*Z0 p*Z1 p)| ≤ (L+2)*p^3 := by
    have h0 : |(b0 β+b1 β*gap)*((Z0 p)^2-p^2)| ≤ (1+L)*p^3 := by
      rw [abs_mul]
      exact mul_le_mul hcg hsq (abs_nonneg _) (by linarith [hg.1,hg.2])
    have h1 : |2*b1 β*Z0 p*Z1 p| ≤ p^3 := by
      rw [show 2*b1 β*Z0 p*Z1 p=(2*b1 β)*(Z0 p*Z1 p) by ring,abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.2.1)]
      have hh := mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.2.1)
      have hb := mul_le_mul_of_nonneg_right hc.2.2 (by positivity : 0 ≤ p^3)
      nlinarith
    rw [abs_mul]
    exact (mul_le_mul hex ((abs_add_le _ _).trans (add_le_add h0 h1))
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans (by ring_nf; rfl)
  rw [show twoCoefficient β p gap-p^2*(b0 β+kernel β gap) =
    2*(b0 β*(p-Z0 p-p^2/2)+b1 β*integratedZ1 p)+
      Real.exp (-gap)*((b0 β+b1 β*gap)*((Z0 p)^2-p^2)+
        2*b1 β*Z0 p*Z1 p) by unfold twoCoefficient kernel; ring]
  have hh := (abs_add_le _ _).trans (add_le_add hself hcross)
  nlinarith [pow_nonneg hp 3]

def peak (β : ℝ) : ℝ := 1-b0 β/b1 β

theorem peak_bounds {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    peak β ∈ Ioo (0 : ℝ) 1 := by
  have hb : 0 < b1 β := by dsimp [b1]; linarith [hβ.1,hβ.2]
  have h0 : 0 < b0 β := by dsimp [b0]; linarith [hβ.1]
  have hlt : b0 β < b1 β := by dsimp [b0,b1]; linarith [hβ.2]
  have hd := (div_lt_one hb).mpr hlt
  have hp := div_pos h0 hb
  dsimp [peak]
  constructor <;> linarith

theorem kernel_deriv (β z : ℝ) : HasDerivAt (kernel β)
    (Real.exp (-z)*(b1 β-b0 β-b1 β*z)) z := by
  convert ((hasDerivAt_id z).neg.exp).mul
    (((hasDerivAt_id z).const_mul (b1 β)).const_add (b0 β)) using 1
  · rfl
  · dsimp only [id_eq,Pi.neg_apply]
    ring

theorem kernel_strictMono {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (kernel β) (Iic (peak β)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) (by unfold kernel; fun_prop)
  intro z hz
  rw [interior_Iic] at hz
  rw [(kernel_deriv β z).deriv]
  have hb : 0 < b1 β := by dsimp [b1]; linarith [hβ.1,hβ.2]
  have hh : z < 1-b0 β/b1 β := hz
  have hd := (div_lt_iff₀ hb).mp (show b0 β/b1 β < 1-z by linarith)
  exact mul_pos (Real.exp_pos _) (by nlinarith)

theorem kernel_strictAnti {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (kernel β) (Ici (peak β)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (by unfold kernel; fun_prop)
  intro z hz
  rw [interior_Ici] at hz
  rw [(kernel_deriv β z).deriv]
  have hb : 0 < b1 β := by dsimp [b1]; linarith [hβ.1,hβ.2]
  have hh : 1-b0 β/b1 β < z := hz
  have hd := (lt_div_iff₀ hb).mp (show 1-z < b0 β/b1 β by linarith)
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by nlinarith)

theorem kernel_unique_peak {β gap : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hne : gap ≠ peak β) : kernel β gap < kernel β (peak β) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact kernel_strictMono hβ hlt.le (by change peak β ≤ peak β; rfl) hlt
  · exact kernel_strictAnti hβ (by change peak β ≤ peak β; rfl) hgt.le hgt

theorem half_peak : peak (1/2)=6/7 := by norm_num [peak,b0,b1]

end
end MindFormal.A695LearningValue.LearningKernels
