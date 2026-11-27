import MindFormal.Tools.ScalarOU
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
set_option linter.style.header false

/-! The scale integral for the absorbing, unreflected scalar comparison in OC1.7.
This module proves the boundary-value equation, not its probability interpretation. -/
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory

/-- OC1.7's positive scale density; K = nu/(4 upsilon^2). -/
def density (K d z : ℝ) : ℝ := Real.exp (K * (z ^ 2 - 2 * d * z))

/-- The scale primitive, based at the lower absorbing endpoint. -/
def scale (K d a z : ℝ) : ℝ := ∫ y in a..z, density K d y

/-- The solution of the absorbing two-boundary ODE. -/
def probability (K d a b z : ℝ) : ℝ := scale K d a z / scale K d a b

/-- OC1.8's positive-side integral. The negative-side integral is `mass K (-d) L`. -/
def mass (K d L : ℝ) : ℝ := ∫ z in (0 : ℝ)..L, Real.exp (K * (z ^ 2 + 2 * d * z))

/-- The symmetric-interval scale ratio starting at zero. -/
def accuracy (K d L : ℝ) : ℝ := mass K d L / (mass K d L + mass K (-d) L)

theorem density_pos (K d z : ℝ) : 0 < density K d z := Real.exp_pos _

theorem density_continuous (K d : ℝ) : Continuous (density K d) := by
  unfold density
  fun_prop

theorem scale_pos (K d : ℝ) {a b : ℝ} (hab : a < b) : 0 < scale K d a b := by
  exact intervalIntegral.integral_pos hab (density_continuous K d).continuousOn
    (fun z _ ↦ (density_pos K d z).le) ⟨a, ⟨le_rfl, hab.le⟩, density_pos K d a⟩

theorem scale_derivative (K d a z : ℝ) :
    HasDerivAt (scale K d a) (density K d z) z := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((density_continuous K d).intervalIntegrable a z)
    ((density_continuous K d).stronglyMeasurableAtFilter volume (nhds z))
    (density_continuous K d).continuousAt

theorem density_derivative (K d z : ℝ) :
    HasDerivAt (density K d) (2 * K * (z-d) * density K d z) z := by
  have hp : HasDerivAt (fun y : ℝ ↦ K * (y^2-2*d*y)) (K*(2*z-2*d)) z := by
    convert ((((hasDerivAt_id z).pow 2).sub
      ((hasDerivAt_id z).const_mul (2*d))).const_mul K) using 1 <;> simp
  convert hp.exp using 1 <;> (try unfold density) <;> ring

theorem probability_lower (K d a b : ℝ) : probability K d a b a = 0 := by
  simp [probability, scale]

theorem probability_upper (K d : ℝ) {a b : ℝ} (hab : a < b) :
    probability K d a b b = 1 := div_self (ne_of_gt (scale_pos K d hab))

theorem probability_derivative (K d a b z : ℝ) :
    HasDerivAt (probability K d a b) (density K d z / scale K d a b) z := by
  exact (scale_derivative K d a z).div_const _

theorem probability_second_derivative (K d a b z : ℝ) :
    HasDerivAt (fun y ↦ density K d y / scale K d a b)
      (2*K*(z-d)*density K d z / scale K d a b) z :=
  (density_derivative K d z).div_const _

/-- OC1.7: with the source's positive contrast noise, the scale ratio solves
2 upsilon^2 p'' + nu(d-z)p' = 0. No martingale conclusion is assumed. -/
theorem scale_ode (ν υ d a b z : ℝ) (hυ : υ ≠ 0) :
    2*υ^2*(2*(ν/(4*υ^2))*(z-d)*density (ν/(4*υ^2)) d z /
      scale (ν/(4*υ^2)) d a b) +
    ν*(d-z)*(density (ν/(4*υ^2)) d z / scale (ν/(4*υ^2)) d a b) = 0 := by
  field_simp
  ring

theorem mass_pos (K d : ℝ) {L : ℝ} (hL : 0 < L) : 0 < mass K d L := by
  unfold mass
  apply intervalIntegral.integral_pos hL (by fun_prop)
  · intro z _; exact (Real.exp_pos _).le
  · exact ⟨0, ⟨le_rfl, hL.le⟩, Real.exp_pos _⟩

theorem accuracy_between (K d : ℝ) {L : ℝ} (hL : 0 < L) :
    0 < accuracy K d L ∧ accuracy K d L < 1 := by
  have hp := mass_pos K d hL
  have hm := mass_pos K (-d) hL
  exact ⟨div_pos hp (add_pos hp hm), (div_lt_one (add_pos hp hm)).mpr (by linarith)⟩

theorem accuracy_symmetry (K d : ℝ) {L : ℝ} (hL : 0 < L) :
    accuracy K (-d) L = 1 - accuracy K d L := by
  have h := ne_of_gt (add_pos (mass_pos K d hL) (mass_pos K (-d) hL))
  simp only [accuracy, neg_neg]
  rw [add_comm (mass K (-d) L)]
  field_simp
  ring

theorem accuracy_zero (K : ℝ) {L : ℝ} (hL : 0 < L) : accuracy K 0 L = 1/2 := by
  have h := ne_of_gt (mass_pos K 0 hL)
  simp only [accuracy, neg_zero]
  field_simp
  ring

/-- The negative half of the scale integral is A-plus by reflection. -/
theorem negative_half (K d L : ℝ) : scale K d (-L) 0 = mass K d L := by
  unfold scale mass
  have h := intervalIntegral.integral_comp_neg (f := density K d) (a := (0:ℝ)) (b := L)
  simp only [neg_zero] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro z _
  unfold density
  ring

/-- The positive half is A-minus. -/
theorem positive_half (K d L : ℝ) : scale K d 0 L = mass K (-d) L := by
  unfold scale mass
  apply intervalIntegral.integral_congr
  intro z _
  unfold density
  ring

/-- OC1.7 and OC1.8 are the same scale ratio. -/
theorem symmetric_ratio (K d L : ℝ) : probability K d (-L) L 0 = accuracy K d L := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((density_continuous K d).intervalIntegrable (-L) 0)
    ((density_continuous K d).intervalIntegrable 0 L)
  change scale K d (-L) 0 + scale K d 0 L = scale K d (-L) L at h
  rw [negative_half, positive_half] at h
  simp only [probability, accuracy, negative_half, ← h]

/-- Increasing the signed advantage strictly increases A-plus for positive K and L. -/
theorem mass_strictMono {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    StrictMono (fun d ↦ mass K d L) := by
  intro d e hde
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hL (by fun_prop) (by fun_prop)
  · intro z hz
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos hK (mul_pos (sub_pos.mpr hde) hz.1)]
  · refine ⟨L, ⟨hL.le, le_rfl⟩, Real.exp_lt_exp.mpr ?_⟩
    nlinarith [mul_pos hK (mul_pos (sub_pos.mpr hde) hL)]

/-- OC1.9's discrimination direction, proved for the exact integral ratio. -/
theorem accuracy_strictMono {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    StrictMono (fun d ↦ accuracy K d L) := by
  intro d e hde
  have hp := mass_pos K d hL
  have hq := mass_pos K e hL
  have hr := mass_pos K (-d) hL
  have hs := mass_pos K (-e) hL
  have h1 := mass_strictMono hK hL hde
  have h2 := mass_strictMono hK hL (neg_lt_neg hde)
  unfold accuracy
  apply (div_lt_div_iff₀ (add_pos hp hr) (add_pos hq hs)).mpr
  nlinarith [mul_lt_mul_of_pos_left h2 hp, mul_lt_mul_of_pos_right h1 hr]

/-- Positive correct advantage puts accuracy strictly above chance. -/
theorem accuracy_gt_half {K d L : ℝ} (hK : 0 < K) (hd : 0 < d) (hL : 0 < L) :
    1/2 < accuracy K d L := by
  simpa [accuracy_zero K hL] using accuracy_strictMono hK hL hd

end
end MindFormal.ScalarExit
