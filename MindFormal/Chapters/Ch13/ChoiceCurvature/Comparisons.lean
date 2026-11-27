import MindFormal.Chapters.Ch13.ChoiceCurvature.Curves
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ChoiceCurvature
noncomputable section
open Prospect Filter Topology

def gainGap (K P H w υ h d : ℝ) : ℝ := w * F K P H h - F K P H (υ*h) + d
def lossGap (K P H w υ h d : ℝ) : ℝ := F K P H (υ*h) - w * F K P H h + d

theorem score_tests {K P H w υ h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hden : 0 < P + H*h) :
    (0 < gainGap K P H w υ h 0 ↔ ratio P H υ h < w) ∧
    (lossGap K P H w υ h 0 < 0 ↔ ratio P H υ h < w) ∧
    (gainGap K P H w υ h 0 < 0 ↔ w < ratio P H υ h) ∧
    (0 < lossGap K P H w υ h 0 ↔ w < ratio P H υ h) := by
  have hf := magnitude_positive hK hh hden
  have hr := ratio_identity (υ := υ) hK hh hden
  have h₁ : 0 < gainGap K P H w υ h 0 ↔ ratio P H υ h < w := by
    rw [← hr, div_lt_iff₀ hf]
    dsimp [gainGap]
    constructor <;> intro h <;> linarith
  have h₂ : gainGap K P H w υ h 0 < 0 ↔ w < ratio P H υ h := by
    rw [← hr, lt_div_iff₀ hf]
    dsimp [gainGap]
    constructor <;> intro h <;> linarith
  have he : lossGap K P H w υ h 0 = -gainGap K P H w υ h 0 := by
    dsimp [lossGap, gainGap]; ring
  exact ⟨h₁, by rw [he]; simpa using h₁, h₂, by rw [he]; simpa using h₂⟩

theorem signed_residual_margins {K P H w υ h d actual ε : ℝ}
    (hbound : |actual - gainGap K P H w υ h d| ≤ ε) :
    (ε < gainGap K P H w υ h d → 0 < actual) ∧
    (ε < -gainGap K P H w υ h d → actual < 0) := by
  have hb := abs_le.mp hbound
  constructor <;> intro h <;> linarith

theorem stake_regimes {P H p w h : ℝ} (hP : 0 < P) (hH : 0 < H)
    (hp : 0 < p) (hp1 : p < 1) (hh : 0 < h) :
    (p < w → w < 1 →
      (ratio P H p h < w ↔ h < P*(w-p)/(H*p*(1-w)))) ∧
    (w ≤ p → ¬ratio P H p h < w) ∧
    (1 ≤ w → ratio P H p h < w) := by
  have hd : 0 < P + H*p*h := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro _ hw1
    have hc : 0 < H*p*(1-w) := by positivity
    rw [ratio, div_lt_iff₀ hd, lt_div_iff₀ hc]
    constructor <;> intro h <;> nlinarith
  · intro hw
    exact not_lt_of_ge ((ratio_bounds hP hH hp hp1 hh).1.le.trans' hw)
  · intro hw
    exact ((ratio_bounds hP hH hp hp1 hh).2).trans_le hw

theorem zero_slope (P p h w : ℝ) (hP : 0 < P) : ratio P 0 p h < w ↔ p < w := by
  simp [ratio, hP.ne']

theorem eventual_small_chance {P H h J₀ J₁ : ℝ} (hP : 0 < P) (hJ : 0 < J₀) :
    ∃ δ > 0, ∀ p : ℝ, 0 < p → p < δ → p < 1 ∧
      0 < P+H*p*h ∧ ratio P H p h < J₀+J₁*p := by
  have hd : ContinuousAt (fun p : ℝ ↦ P + H*p*h) 0 := by fun_prop
  have hr : ContinuousAt (fun p : ℝ ↦ ratio P H p h) 0 := by
    unfold ratio
    exact (by fun_prop : ContinuousAt (fun p : ℝ ↦ p*(P+H*h)) 0).div hd (by simpa using hP.ne')
  have hw : ContinuousAt (fun p : ℝ ↦ J₀+J₁*p) 0 := by fun_prop
  have he : ∀ᶠ p in 𝓝 (0 : ℝ), p < 1 ∧ 0 < P+H*p*h ∧ ratio P H p h < J₀+J₁*p := by
    filter_upwards [eventually_lt_nhds (by norm_num : (0:ℝ) < 1),
      hd.eventually (lt_mem_nhds (by simpa using hP)),
      (hr.sub hw).eventually (gt_mem_nhds
        (show (ratio P H 0 h - (J₀+J₁*0)) < (0:ℝ) by
          simpa [ratio] using neg_lt_zero.mpr hJ))] with p hp hd hpw
    change ratio P H p h - (J₀+J₁*p) < 0 at hpw
    exact ⟨hp, hd, by linarith⟩
  rcases Metric.eventually_nhds_iff.mp he with ⟨δ,hδ,hδp⟩
  refine ⟨δ,hδ,fun p hp hpδ ↦ hδp ?_⟩
  simpa [Real.dist_eq, abs_of_pos hp] using hpδ

end
end MindFormal.ChoiceCurvature
