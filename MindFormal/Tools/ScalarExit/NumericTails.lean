import MindFormal.Tools.ScalarExit.NumericPolynomials
import MindFormal.Tools.ScalarExit.GaussianIntegral
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal BigOperators

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Taylor integration with an explicit remainder, before normalizing. -/
theorem hard_gaussian_integral :
    (∫ z in (-101/50:ℝ)..(101/50:ℝ),Real.exp ((-111/404:ℝ)*z^2)) ≤ (29273635869/10000000000:ℝ) := by
  have hb := quadratic_integral_bound (-111/404:ℝ) 0 (-101/50) (101/50) 2 20
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) hardGaussPoly hardGaussPoly_derivative
  · norm_num [hardGaussPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul] at *
    have hh := (abs_le.mp hb).2
    linarith
  · have hsq : z^2 ≤ (101/50:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward normalization of the Gaussian confinement mass. -/
theorem hard_gaussian_mass :
    (gaussianReal 0 (202/111:ℝ≥0)).real (Icc (-101/50:ℝ) (101/50)) ≤ (43285511/50000000:ℝ) := by
  simp only [neg_div]
  rw [gaussian_window _ (by norm_num) _ (by norm_num)]
  have hs : (3381459027/1000000000:ℝ) ≤ Real.sqrt (2*Real.pi*(202/111:ℝ≥0)) := by
    have hp := Real.pi_gt_d20
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi*(202/111:ℝ≥0))
    have hn := Real.sqrt_nonneg (2*Real.pi*(202/111:ℝ≥0))
    norm_num only [NNReal.coe_div,NNReal.coe_ofNat] at hsq hn ⊢
    nlinarith
  apply (div_le_iff₀ (by positivity)).mpr
  have hi := hard_gaussian_integral
  have he : (fun z : ℝ ↦ Real.exp (-(z^2)/(2*(202/111:ℝ≥0))))=
      (fun z ↦ Real.exp ((-111/404:ℝ)*z^2)) := by funext z; congr 1; norm_num; ring
  rw [he]
  nlinarith

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- OC1.15's printed finite control includes every full deterministic block. -/
theorem hard_control_tail :
    blockBill 1 (1/50:ℝ) (1/5) (101/500) 300 (202/111:ℝ≥0) < (67/1250000000000:ℝ) := by
  have he : {z : ℝ | |(2*(1/5:ℝ))*z| ≤
      2*(101/500)+1*(|(1/50:ℝ)|+101/500)*(202/111:ℝ≥0)}=
      Icc (-101/50) (101/50) := by
    ext z
    simp only [mem_ofPred_eq,mem_Icc,abs_le]
    norm_num
    constructor <;> intro hz <;> constructor <;> linarith [hz.1,hz.2]
  unfold blockBill
  rw [he]
  have hn : ⌊(300:ℝ≥0)/(202/111:ℝ≥0)⌋₊=164 := by norm_num
  rw [hn]
  have hp := pow_le_pow_left₀ (measureReal_nonneg : 0 ≤
    (gaussianReal 0 (202/111:ℝ≥0)).real (Icc (-101/50:ℝ) (101/50))) hard_gaussian_mass 164
  exact hp.trans_lt (by norm_num)

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Taylor integration with an explicit remainder, before normalizing. -/
theorem easy_gaussian_integral :
    (∫ z in (-101/50:ℝ)..(101/50:ℝ),Real.exp ((-151/404:ℝ)*z^2)) ≤ (2665149373/1000000000:ℝ) := by
  have hb := quadratic_integral_bound (-151/404:ℝ) 0 (-101/50) (101/50) 2 20
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) easyGaussPoly easyGaussPoly_derivative
  · norm_num [easyGaussPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul] at *
    have hh := (abs_le.mp hb).2
    linarith
  · have hsq : z^2 ≤ (101/50:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward normalization of the Gaussian confinement mass. -/
theorem easy_gaussian_mass :
    (gaussianReal 0 (202/151:ℝ≥0)).real (Icc (-101/50:ℝ) (101/50)) ≤ (91927281/100000000:ℝ) := by
  simp only [neg_div]
  rw [gaussian_window _ (by norm_num) _ (by norm_num)]
  have hs : (2899193119/1000000000:ℝ) ≤ Real.sqrt (2*Real.pi*(202/151:ℝ≥0)) := by
    have hp := Real.pi_gt_d20
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi*(202/151:ℝ≥0))
    have hn := Real.sqrt_nonneg (2*Real.pi*(202/151:ℝ≥0))
    norm_num only [NNReal.coe_div,NNReal.coe_ofNat] at hsq hn ⊢
    nlinarith
  apply (div_le_iff₀ (by positivity)).mpr
  have hi := easy_gaussian_integral
  have he : (fun z : ℝ ↦ Real.exp (-(z^2)/(2*(202/151:ℝ≥0))))=
      (fun z ↦ Real.exp ((-151/404:ℝ)*z^2)) := by funext z; congr 1; norm_num; ring
  rw [he]
  nlinarith

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- OC1.15's printed finite control includes every full deterministic block. -/
theorem easy_control_tail :
    blockBill 1 (1/10:ℝ) (1/5) (101/500) 300 (202/151:ℝ≥0) < (81/12500000000:ℝ) := by
  have he : {z : ℝ | |(2*(1/5:ℝ))*z| ≤
      2*(101/500)+1*(|(1/10:ℝ)|+101/500)*(202/151:ℝ≥0)}=
      Icc (-101/50) (101/50) := by
    ext z
    simp only [mem_ofPred_eq,mem_Icc,abs_le]
    norm_num
    constructor <;> intro hz <;> constructor <;> linarith [hz.1,hz.2]
  unfold blockBill
  rw [he]
  have hn : ⌊(300:ℝ≥0)/(202/151:ℝ≥0)⌋₊=224 := by norm_num
  rw [hn]
  have hp := pow_le_pow_left₀ (measureReal_nonneg : 0 ≤
    (gaussianReal 0 (202/151:ℝ≥0)).real (Icc (-101/50:ℝ) (101/50))) easy_gaussian_mass 224
  exact hp.trans_lt (by norm_num)

end
end MindFormal.ScalarExit
