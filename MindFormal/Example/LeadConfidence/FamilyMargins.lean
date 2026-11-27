import MindFormal.Example.LeadConfidence.FamilyWriters
import MindFormal.Example.LeadConfidence.FamilyLoading
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set Filter Topology
open scoped NNReal

/-- Explicit polynomial bounds for the positive-parameter neighbourhood.
The two answer residuals are zero and their contrast amplitude is unchanged. -/
theorem family_polynomial_bounds {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    2*r^2*(5*r^2+7*(r^2)^2+12*r^2*(2*r)+2*r) ≤ 76*r^3 ∧
    8*(r^2)^3+96*(r^2)^3*(2*r) ≤ 200*r^3 ∧
    7*(7*r^2+24*r) ≤ 217*r := by
  have h2 : r^2 ≤ r := by nlinarith
  have h3 : r^3 ≤ r^2 := by nlinarith [mul_nonneg hr hr]
  have h4 : r^4 ≤ r^3 := by nlinarith [mul_nonneg hr hr,mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]
  have h5 : r^5 ≤ r^3 := by nlinarith [mul_le_mul_of_nonneg_left h4 hr]
  have h6 : r^6 ≤ r^3 := by nlinarith [mul_le_mul_of_nonneg_left h5 hr]
  have h7 : r^7 ≤ r^3 := by nlinarith [mul_le_mul_of_nonneg_left h6 hr]
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Every fixed finite horizon has positive auxiliary parameters satisfying
both strict writer closures and arbitrarily small support and noise bills.
This is an existence statement for the coefficients, not an assumed path tube. -/
theorem positive_family_neighbourhood (H : ℝ≥0) {δ : ℝ} (hδ : 0<δ) :
    ∃ r : ℚ, 0<r ∧ (r:ℝ)<1/4 ∧
      (r:ℝ)^2+(H:ℝ)*(76*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ) ∧
      (H:ℝ)*(200*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ) ∧
      217*(r:ℝ)<δ ∧ 208*(H:ℝ)*(r:ℝ)^2<δ := by
  have hmin : (0:ℝ) < min (1/4) (min (1/(4*(1+200*(H:ℝ))))
      (min (δ/218) (δ/(209*((H:ℝ)+1))))) := by positivity
  obtain ⟨r,hr0,hr⟩ := exists_rat_btwn hmin
  have hrH := (lt_min_iff.mp (lt_min_iff.mp hr).2).1
  have hrδ := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hr).2).2).1
  have hrN := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hr).2).2).2
  have hr1 : (r:ℝ)<1 := lt_trans (lt_min_iff.mp hr).1 (by norm_num)
  have hr2 : (r:ℝ)^2<(r:ℝ) := by nlinarith
  have hrH' : (r:ℝ)*(4*(1+200*(H:ℝ)))<1 := (lt_div_iff₀ (by positivity)).mp hrH
  have hH : 0 ≤ (H:ℝ) := H.coe_nonneg
  have hrH2 : 800*(H:ℝ)*(r:ℝ)^2<(r:ℝ) := by nlinarith [mul_lt_mul_of_pos_right hrH' hr0]
  have hrH3 : 800*(H:ℝ)*(r:ℝ)^3<(r:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hr2.le (by positivity : 0 ≤ 800*(H:ℝ)*(r:ℝ))]
  refine ⟨r,by exact_mod_cast hr0,(lt_min_iff.mp hr).1,?_,?_,?_,?_⟩
  · nlinarith [(lt_min_iff.mp hr).1,mul_lt_mul_of_pos_right (lt_min_iff.mp hr).1 hr0]
  · nlinarith
  · linarith [(lt_div_iff₀ (by norm_num : (0:ℝ)<218)).mp hrδ]
  · have hh := (lt_div_iff₀ (by positivity)).mp hrN
    have hm := mul_le_mul_of_nonneg_left hr2.le (by positivity : 0 ≤ 208*(H:ℝ))
    nlinarith

end
end MindFormal.LeadConfidence
