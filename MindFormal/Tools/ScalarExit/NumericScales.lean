import MindFormal.Tools.ScalarExit.NumericPolynomials
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward rational enclosure of the printed hard control's upper num. -/
theorem hard_upper_num :
    scale (25/4) (1/50:ℝ) (-101/500:ℝ) (0/1:ℝ) ∈ Icc (113240399/500000000:ℝ) (283101/1250000:ℝ) := by
  have hb := quadratic_integral_bound (25/4:ℝ) (-1/4:ℝ) (-101/500:ℝ) (0/1:ℝ) 1 12
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) hardPoly hardPoly_derivative
  · change (∫ z in (-101/500:ℝ)..(0/1:ℝ),Real.exp ((25/4)*(z^2-2*(1/50:ℝ)*z))) ∈ _
    have he : (fun z : ℝ ↦ Real.exp ((25/4)*(z^2-2*(1/50:ℝ)*z)))=
        (fun z ↦ Real.exp ((25/4:ℝ)*z^2+(-1/4:ℝ)*z)) := by funext z; congr 1; ring
    rw [he]
    norm_num [hardPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul,zero_div] at *
    have h := abs_le.mp hb
    constructor <;> linarith
  · have hl : -101/500 ≤ z := by linarith [hz.1]
    have hu : z ≤ 101/500 := by linarith [hz.2]
    have hsq : z^2 ≤ (101/500:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward rational enclosure of the printed hard control's lower num. -/
theorem hard_lower_num :
    scale (25/4) (1/50:ℝ) (-99/500:ℝ) (0/1:ℝ) ∈ Icc (22108129/100000000:ℝ) (221081293/1000000000:ℝ) := by
  have hb := quadratic_integral_bound (25/4:ℝ) (-1/4:ℝ) (-99/500:ℝ) (0/1:ℝ) 1 12
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) hardPoly hardPoly_derivative
  · change (∫ z in (-99/500:ℝ)..(0/1:ℝ),Real.exp ((25/4)*(z^2-2*(1/50:ℝ)*z))) ∈ _
    have he : (fun z : ℝ ↦ Real.exp ((25/4)*(z^2-2*(1/50:ℝ)*z)))=
        (fun z ↦ Real.exp ((25/4:ℝ)*z^2+(-1/4:ℝ)*z)) := by funext z; congr 1; ring
    rw [he]
    norm_num [hardPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul,zero_div] at *
    have h := abs_le.mp hb
    constructor <;> linarith
  · have hl : -101/500 ≤ z := by linarith [hz.1]
    have hu : z ≤ 101/500 := by linarith [hz.2]
    have hsq : z^2 ≤ (101/500:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward rational enclosure of the printed hard control's upper den. -/
theorem hard_upper_den :
    scale (25/4) (1/50:ℝ) (-101/500:ℝ) (99/500:ℝ) ∈ Icc (218226799/500000000:ℝ) (218226801/500000000:ℝ) := by
  have hb := quadratic_integral_bound (25/4:ℝ) (-1/4:ℝ) (-101/500:ℝ) (99/500:ℝ) 1 12
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) hardPoly hardPoly_derivative
  · change (∫ z in (-101/500:ℝ)..(99/500:ℝ),Real.exp ((25/4)*(z^2-2*(1/50:ℝ)*z))) ∈ _
    have he : (fun z : ℝ ↦ Real.exp ((25/4)*(z^2-2*(1/50:ℝ)*z)))=
        (fun z ↦ Real.exp ((25/4:ℝ)*z^2+(-1/4:ℝ)*z)) := by funext z; congr 1; ring
    rw [he]
    norm_num [hardPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul,zero_div] at *
    have h := abs_le.mp hb
    constructor <;> linarith
  · have hl : -101/500 ≤ z := by linarith [hz.1]
    have hu : z ≤ 101/500 := by linarith [hz.2]
    have hsq : z^2 ≤ (101/500:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward rational enclosure of the printed hard control's lower den. -/
theorem hard_lower_den :
    scale (25/4) (1/50:ℝ) (-99/500:ℝ) (101/500:ℝ) ∈ Icc (217969879/500000000:ℝ) (435939763/1000000000:ℝ) := by
  have hb := quadratic_integral_bound (25/4:ℝ) (-1/4:ℝ) (-99/500:ℝ) (101/500:ℝ) 1 12
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) hardPoly hardPoly_derivative
  · change (∫ z in (-99/500:ℝ)..(101/500:ℝ),Real.exp ((25/4)*(z^2-2*(1/50:ℝ)*z))) ∈ _
    have he : (fun z : ℝ ↦ Real.exp ((25/4)*(z^2-2*(1/50:ℝ)*z)))=
        (fun z ↦ Real.exp ((25/4:ℝ)*z^2+(-1/4:ℝ)*z)) := by funext z; congr 1; ring
    rw [he]
    norm_num [hardPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul,zero_div] at *
    have h := abs_le.mp hb
    constructor <;> linarith
  · have hl : -101/500 ≤ z := by linarith [hz.1]
    have hu : z ≤ 101/500 := by linarith [hz.2]
    have hsq : z^2 ≤ (101/500:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward rational enclosure of the printed easy control's upper num. -/
theorem easy_upper_num :
    scale (25/4) (1/10:ℝ) (-101/500:ℝ) (0/1:ℝ) ∈ Icc (25229511/100000000:ℝ) (31536889/125000000:ℝ) := by
  have hb := quadratic_integral_bound (25/4:ℝ) (-5/4:ℝ) (-101/500:ℝ) (0/1:ℝ) 1 12
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) easyPoly easyPoly_derivative
  · change (∫ z in (-101/500:ℝ)..(0/1:ℝ),Real.exp ((25/4)*(z^2-2*(1/10:ℝ)*z))) ∈ _
    have he : (fun z : ℝ ↦ Real.exp ((25/4)*(z^2-2*(1/10:ℝ)*z)))=
        (fun z ↦ Real.exp ((25/4:ℝ)*z^2+(-5/4:ℝ)*z)) := by funext z; congr 1; ring
    rw [he]
    norm_num [easyPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul,zero_div] at *
    have h := abs_le.mp hb
    constructor <;> linarith
  · have hl : -101/500 ≤ z := by linarith [hz.1]
    have hu : z ≤ 101/500 := by linarith [hz.2]
    have hsq : z^2 ≤ (101/500:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward rational enclosure of the printed easy control's lower num. -/
theorem easy_lower_num :
    scale (25/4) (1/10:ℝ) (-99/500:ℝ) (0/1:ℝ) ∈ Icc (61425027/250000000:ℝ) (245700111/1000000000:ℝ) := by
  have hb := quadratic_integral_bound (25/4:ℝ) (-5/4:ℝ) (-99/500:ℝ) (0/1:ℝ) 1 12
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) easyPoly easyPoly_derivative
  · change (∫ z in (-99/500:ℝ)..(0/1:ℝ),Real.exp ((25/4)*(z^2-2*(1/10:ℝ)*z))) ∈ _
    have he : (fun z : ℝ ↦ Real.exp ((25/4)*(z^2-2*(1/10:ℝ)*z)))=
        (fun z ↦ Real.exp ((25/4:ℝ)*z^2+(-5/4:ℝ)*z)) := by funext z; congr 1; ring
    rw [he]
    norm_num [easyPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul,zero_div] at *
    have h := abs_le.mp hb
    constructor <;> linarith
  · have hl : -101/500 ≤ z := by linarith [hz.1]
    have hu : z ≤ 101/500 := by linarith [hz.2]
    have hsq : z^2 ≤ (101/500:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward rational enclosure of the printed easy control's upper den. -/
theorem easy_upper_den :
    scale (25/4) (1/10:ℝ) (-101/500:ℝ) (99/500:ℝ) ∈ Icc (442168921/1000000000:ℝ) (17686757/40000000:ℝ) := by
  have hb := quadratic_integral_bound (25/4:ℝ) (-5/4:ℝ) (-101/500:ℝ) (99/500:ℝ) 1 12
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) easyPoly easyPoly_derivative
  · change (∫ z in (-101/500:ℝ)..(99/500:ℝ),Real.exp ((25/4)*(z^2-2*(1/10:ℝ)*z))) ∈ _
    have he : (fun z : ℝ ↦ Real.exp ((25/4)*(z^2-2*(1/10:ℝ)*z)))=
        (fun z ↦ Real.exp ((25/4:ℝ)*z^2+(-5/4:ℝ)*z)) := by funext z; congr 1; ring
    rw [he]
    norm_num [easyPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul,zero_div] at *
    have h := abs_le.mp hb
    constructor <;> linarith
  · have hl : -101/500 ≤ z := by linarith [hz.1]
    have hu : z ≤ 101/500 := by linarith [hz.2]
    have hsq : z^2 ≤ (101/500:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

set_option maxHeartbeats 4000000 in
-- Exact rational polynomial and integral bounds require additional elaboration steps.
/-- Outward rational enclosure of the printed easy control's lower den. -/
theorem easy_lower_den :
    scale (25/4) (1/10:ℝ) (-99/500:ℝ) (101/500:ℝ) ∈ Icc (439573957/1000000000:ℝ) (439573961/1000000000:ℝ) := by
  have hb := quadratic_integral_bound (25/4:ℝ) (-5/4:ℝ) (-99/500:ℝ) (101/500:ℝ) 1 12
    (by norm_num) (by norm_num) (fun z hz ↦ ?_) easyPoly easyPoly_derivative
  · change (∫ z in (-99/500:ℝ)..(101/500:ℝ),Real.exp ((25/4)*(z^2-2*(1/10:ℝ)*z))) ∈ _
    have he : (fun z : ℝ ↦ Real.exp ((25/4)*(z^2-2*(1/10:ℝ)*z)))=
        (fun z ↦ Real.exp ((25/4:ℝ)*z^2+(-5/4:ℝ)*z)) := by funext z; congr 1; ring
    rw [he]
    norm_num [easyPoly,Nat.factorial] at hb
    norm_num only [neg_div,neg_mul,zero_div] at *
    have h := abs_le.mp hb
    constructor <;> linarith
  · have hl : -101/500 ≤ z := by linarith [hz.1]
    have hu : z ≤ 101/500 := by linarith [hz.2]
    have hsq : z^2 ≤ (101/500:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg z]

end
end MindFormal.ScalarExit
