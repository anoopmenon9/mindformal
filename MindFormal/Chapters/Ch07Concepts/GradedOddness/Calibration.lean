import MindFormal.Chapters.Ch07Concepts.GradedOddness.Support
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Concepts.GradedOddness
noncomputable section

/-- Completing the square gives a common learned nearest-anchor scale. -/
theorem nearest_anchor (K w z d e : ℝ) (hw : 0<w) :
    K+w*(2*d*z-d^2)≤K+w*(2*e*z-e^2) ↔ (z-e)^2≤(z-d)^2 := by
  have he : (K+w*(2*e*z-e^2))-(K+w*(2*d*z-d^2))=
      w*((z-d)^2-(z-e)^2) := by ring
  rw [← sub_nonneg,he,mul_nonneg_iff_of_pos_left hw,sub_nonneg]

/-- Crossing one adjacent midpoint forces two distinct ordered bins.
The premises concern the prepared receiver inputs, never actual acts. -/
theorem calibrated_bins (anchors : Fin 7 → ℝ) (ordered : StrictMono anchors)
    (K w z0 z1 : ℝ) (hw : 0<w) (k next b0 b1 : Fin 7)
    (adjacent : next.val=k.val+1)
    (lower : z0<(anchors k+anchors next)/2)
    (upper : (anchors k+anchors next)/2<z1)
    (best0 : ∀ j, K+w*(2*anchors j*z0-(anchors j)^2)≤
      K+w*(2*anchors b0*z0-(anchors b0)^2))
    (best1 : ∀ j, K+w*(2*anchors j*z1-(anchors j)^2)≤
      K+w*(2*anchors b1*z1-(anchors b1)^2)) : b0<b1 := by
  have hk : k<next := by change k.val<next.val; omega
  have hb0 : b0<next := by
    by_contra hn
    have hn' : next≤b0 := le_of_not_gt hn
    have hd := ordered (hk.trans_le hn')
    have hnext := ordered.monotone hn'
    have hneg : w*(anchors b0-anchors k)*(2*z0-anchors k-anchors b0)<0 :=
      mul_neg_of_pos_of_neg (mul_pos hw (sub_pos.mpr hd)) (by linarith)
    rw [← anchor_difference K w (anchors k) (anchors b0) z0] at hneg
    linarith [best0 k]
  have hb1 : k<b1 := by
    by_contra hn
    have hn' : b1≤k := le_of_not_gt hn
    have hd := ordered (hn'.trans_lt hk)
    have hprev := ordered.monotone hn'
    have hlt := crossed_midpoint (K:=K) hw hd
      (show (anchors b1+anchors next)/2<z1 by linarith)
    linarith [best1 next]
  change b0.val<b1.val
  have h0 : b0.val<next.val := hb0
  have h1 : k.val<b1.val := hb1
  omega

end
end MindFormal.Concepts.GradedOddness
