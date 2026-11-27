import MindFormal.Chapters.Ch13.ProspectCurves
import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Forecast
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ChoiceCurvature
noncomputable section
open Prospect DescriptionWeights Set Filter Topology
open scoped BigOperators

abbrev F := Prospect.branch
def ratio (P H υ h : ℝ) : ℝ := υ * (P + H * h) / (P + H * υ * h)

theorem magnitude_positive {K P H h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hden : 0 < P + H * h) : 0 < F K P H h :=
  div_pos (mul_pos hK hh) hden

/-- Complete-field calibration, including clipping at zero. -/
theorem calibrated_magnitude {γ d g P H h : ℝ}
    (hγ : 0 < γ) (hK : 0 < γ * (d - g * H)) (hh : 0 ≤ h)
    (hden : 0 < P + H * h) :
    γ * max ((g * P + d * h) / (P + H * h) - g) 0 =
      F (γ * (d - g * H)) P H h := by
  have hd : 0 < d - g * H := (mul_pos_iff_of_pos_left hγ).mp hK
  have he : (g * P + d * h) / (P + H * h) - g =
      (d - g * H) * h / (P + H * h) := by
    apply (eq_div_iff hden.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hden.ne']
    ring
  rw [he, max_eq_left (div_nonneg (mul_nonneg hd.le hh) hden.le)]
  dsimp [F, branch]
  ring

structure CurvatureLaw (K P H h : ℝ) : Prop where
  first : HasDerivAt (F K P H) (branchSlope K P H h) h
  second : HasDerivAt (branchSlope K P H) (branchCurvature K P H h) h
  increasing : 0 < branchSlope K P H h
  concave : 0 < H → branchCurvature K P H h < 0
  linear : H = 0 → branchCurvature K P H h = 0 ∧ F K P H h = K / P * h
  convex : H < 0 → 0 < branchCurvature K P H h
  signedLossFirst : HasDerivAt (fun z ↦ -F K P H z) (-branchSlope K P H h) h
  signedLossSecond : HasDerivAt (fun z ↦ -branchSlope K P H z)
    (-branchCurvature K P H h) h

theorem curvature_law {K P H h : ℝ} (hK : 0 < K) (hP : 0 < P)
    (hden : 0 < P + H * h) : CurvatureLaw K P H h := by
  have hKP := mul_pos hK hP
  refine ⟨branch_derivative _ _ _ _ hden.ne',
    branch_second_derivative _ _ _ _ hden.ne',
    div_pos hKP (sq_pos_of_pos hden), ?_, ?_, ?_,
    (branch_derivative _ _ _ _ hden.ne').neg,
    (branch_second_derivative _ _ _ _ hden.ne').neg⟩
  · intro hH
    exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hKP hH]) (pow_pos hden 3)
  · intro hH
    subst H
    simp [branchCurvature, F, branch, div_mul_eq_mul_div]
  · intro hH
    exact div_pos (by nlinarith [mul_neg_of_pos_of_neg hKP hH]) (pow_pos hden 3)

theorem ratio_identity {K P H υ h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (_hden : 0 < P + H * h) : F K P H (υ * h) / F K P H h = ratio P H υ h := by
  dsimp [F, branch, ratio]
  field_simp [hK.ne', hh.ne']

theorem ratio_bounds {P H p h : ℝ} (hP : 0 < P) (hH : 0 < H)
    (hp : 0 < p) (hp1 : p < 1) (hh : 0 < h) : p < ratio P H p h ∧ ratio P H p h < 1 := by
  have hd : 0 < P + H * p * h := by positivity
  rw [ratio, lt_div_iff₀ hd, div_lt_one hd]
  constructor
  · nlinarith [mul_pos (mul_pos hH hh) hp,
      mul_pos (mul_pos (mul_pos hH hh) hp) (by linarith : 0 < 1-p)]
  · nlinarith [mul_pos hP (by linarith : 0 < 1-p)]

/-- A strict, explicit witness that probability overweighting is insufficient. -/
theorem intermediate_weight {P H p h : ℝ} (hP : 0 < P) (hH : 0 < H)
    (hp : 0 < p) (hp1 : p < 1) (hh : 0 < h) :
    ∃ w, p < w ∧ w < ratio P H p h := by
  exact ⟨(p + ratio P H p h) / 2, by linarith [(ratio_bounds hP hH hp hp1 hh).1],
    by linarith [(ratio_bounds hP hH hp hp1 hh).1]⟩

end
end MindFormal.ChoiceCurvature
