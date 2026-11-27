import MindFormal.Tools.ScalarExit.Scale
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set

/-- Conditional label exchange and total probability give OC1.12's two
equivalent mixture expressions, retaining the cue/key fraction. -/
theorem cue_mixture (K d w : ℝ) {L : ℝ} (hL : 0 < L) :
    w*ScalarExit.accuracy K d L+(1-w)*ScalarExit.accuracy K (-d) L =
      1-ScalarExit.accuracy K d L+w*(2*ScalarExit.accuracy K d L-1) := by
  rw [ScalarExit.accuracy_symmetry K d hL]
  ring

/-- With the same unsigned target pair, selecting more misleading items
strictly lowers accuracy and enlarges the gap while leaving confidence fixed. -/
theorem misleading_selection {K d L w₁ w₂ : ℝ} (hK : 0 < K) (hd : 0 < d)
    (hL : 0 < L) (hw : w₁ < w₂) (q : ℝ) :
    let p := ScalarExit.accuracy K d L
    (1-p+w₁*(2*p-1)) < (1-p+w₂*(2*p-1)) ∧
      q-(1-p+w₂*(2*p-1)) < q-(1-p+w₁*(2*p-1)) ∧
      (2*w₁-1)*d < (2*w₂-1)*d := by
  have hp := ScalarExit.accuracy_gt_half hK hd hL
  dsimp only
  have he : 0 < (w₂-w₁)*(2*ScalarExit.accuracy K d L-1) := mul_pos (sub_pos.mpr hw) (by linarith [hp])
  have he' := mul_pos (sub_pos.mpr hw) hd
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

/-- Calibration by selection is possible precisely when the computed
fraction is a permitted probability; it is not supplied by representativeness. -/
theorem mixture_calibration {p : ℝ} (hp : 1/2 < p) (q : ℝ) :
    (∃ w ∈ Icc (0:ℝ) 1, q=1-p+w*(2*p-1)) ↔
      (q-(1-p))/(2*p-1) ∈ Icc (0:ℝ) 1 := by
  have he : 2*p-1 ≠ 0 := ne_of_gt (by linarith)
  constructor
  · rintro ⟨w,hw,hq⟩
    have hc : (q-(1-p))/(2*p-1)=w := by apply (div_eq_iff he).mpr; rw [hq]; ring
    rwa [hc]
  · intro h
    refine ⟨_,h,?_⟩
    rw [div_mul_cancel₀ _ he]
    ring

theorem selection_gap (p q w : ℝ) (hp : 2*p-1 ≠ 0) :
    q-(1-p+w*(2*p-1))=((q-(1-p))/(2*p-1)-w)*(2*p-1) := by
  rw [sub_mul,div_mul_cancel₀ _ hp]
  ring

/-- The zero-advantage mixture is always chance, regardless of selection. -/
theorem chance_mixture (K w q : ℝ) {L : ℝ} (hL : 0 < L) :
    q-(w*ScalarExit.accuracy K 0 L+(1-w)*ScalarExit.accuracy K 0 L)=q-1/2 := by
  rw [ScalarExit.accuracy_zero K hL]
  ring

end
end MindFormal.LeadConfidence
